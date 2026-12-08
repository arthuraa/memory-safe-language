From Stdlib Require Import String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype choice seq order ssrnum ssrint ssralg
  bigop.
From deriving Require Import deriving.
From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import nominal.

From memsafe Require Import basic structured.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Separation.

Local Open Scope fset_scope.
Local Open Scope state_scope.

Local Notation locals := {fmap string -> value}.
Local Notation heap := {fmap ptr -> value}.
Local Notation state := (locals * heap)%type.

Implicit Type (e : expr) (c : com) (ls : locals) (h : heap)
              (s : state) (π : {fperm name}) (v : value)
              (P Q R : state -> Prop).

(** [allr Q rx] holds when [Q] holds for every representative of [rx].  [Q]
    need not be finitely supported, so we cannot use [elimr]. *)
Definition allr P (rx : restr state) :=
  forall A s, rx = Restr A s -> P s.

Definition triple P c Q :=
  forall s k, vars_c c `<=` domm s.1 ->
              P s ->
              match eval_com c s k with
              | Done rs' => allr Q rs'
              | Error    => False
              | NotYet   => True
              end.

Definition separating_conjunction P Q s :=
  exists ls h1 h2,
    [/\ s = (ls, unionm h1 h2),
        P (ls, h1),
        Q (ls, h2) &
        names (domm h1) `#` names (domm h2) ].

Local Infix "*" := separating_conjunction.

Definition ind_vars (xs : {fset string}) P :=
  forall s s', P s ->
               (forall x, x \notin xs -> s.1 x = s'.1 x) ->
               s.2 = s'.2 ->
               P s'.

Lemma namesm0 (T S : decNominalOrdType) : names (@emptym T S) = fset0.
Proof. by apply/eqP; rewrite -fsubset0; apply/names_fsubsetP; solve_supp. Qed.

(** Renaming a representative of a restriction gives another representative. *)
Lemma allr_rename P A s π :
  allr P (Restr A s) ->
  finsupp π `#` names s `\` A ->
  P (rename π s).
Proof.
move=> Ps dis; apply: (Ps (rename π A)).
rewrite -[LHS](@renameJ _ π) ?namesrE //.
by rewrite (rename_funEV2 (Restr_eqvar _)).
Qed.

Lemma names_lift π A ls h1 h2 :
  names (domm h1) `#` names (domm h2) ->
  finsupp π `#` names (ls, unionm h1 h2) `\` A ->
  finsupp π `#` names (ls, h1) `\` A /\ finsupp π `#` names (ls, h2) `\` A.
Proof.
move=> dis; rewrite !namespE /= (namesm_union_disjoint (fdisjoint_names_domm dis)).
rewrite !fsetDUl !fdisjointUr.
by case/andP=> [-> /andP [-> ->]]; split.
Qed.

(** The part of the frame rules dealing with the frame [R]. *)
Lemma frame_R R c ls h1 h2 ls' h1' A k :
  ind_vars (mod_vars_c c) R ->
  R (ls, h2) ->
  eval_com c (ls, h1) k = Done (Restr A (ls', h1')) ->
  names h2 `#` A ->
  allr R (Restr A (ls', h2)).
Proof.
move=> ind ph2 ev dis2 /= A' s2' /Restr_eqP [π].
rewrite namespE fsetDUl /= (elimT fsetDidPl dis2) fdisjointUr.
case/andP=> dis_ls' dis_h2 [_ <-].
rewrite renamepE /= (renameJ dis_h2).
apply: (ind _ _ ph2) => //= x nin_x.
have := mod_vars_cP ev nin_x.
set f := (X in mapr X).
have fsf : supp f fset0 by rewrite /f; solve_supp.
rewrite (maprE _ fsf) ?fdisjoint0s // /f /=.
case/esym/Restr_eq0 => e dis_x.
rewrite renamemE renameT -e renameJ //.
apply: fdisjointSr dis_ls'.
have sub_x : names (ls' x) `<=` names ls' by apply/names_fsubsetP; solve_supp.
apply/fsubsetP=> /= i in_i; apply/fsetDP; split.
  by apply: (fsubsetP sub_x); rewrite -e.
by move: i in_i; apply/fdisjointP; rewrite fdisjoint_sym.
Qed.

Lemma sc_lift P Q A ls h1 h2 :
  allr P (Restr A (ls, h1)) ->
  allr Q (Restr A (ls, h2)) ->
  names (domm h1) `#` names (domm h2) ->
  allr (P * Q) (Restr A (ls, unionm h1 h2)).
Proof.
move=> Ph1 Qh2 dis A12 s /Restr_eqP [π ids_π [_ <-]].
have [dis_π1 dis_π2] := names_lift dis ids_π.
exists (rename π ls), (rename π h1), (rename π h2).
rewrite renamepE /= (rename_funEV2 (unionm_eqvar _ _)); split=> //.
- by have := allr_rename Ph1 dis_π1; rewrite renamepE.
- by have := allr_rename Qh2 dis_π2; rewrite renamepE.
by rewrite -!(rename_funEV (domm_eqvar _ _)) -!(rename_funEV (names_eqvar _)) -(rename_funEV2 (fdisjoint_eqvar _)) dis renameT.
Qed.

Lemma frame_rule P Q R c :
  triple P c Q ->
  ind_vars (mod_vars_c c) R ->
  triple (P * R) c (Q * R).
Proof.
move=> t ind s k sub [ls [h1 [h2 [e ph1 ph2 dis]]]].
rewrite {}e {s} in sub *.
move/(_ (ls, h1) k sub ph1): t.
rewrite -{2}[ls]unionm0.
case ev: (eval_com c (ls, h1) k)=> [rs'| |] //=; first last.
  by rewrite (@frame_loop _ (ls, h1) (emptym, h2)).
move=> Q_rs'; rewrite (@frame_ok _ (ls, h1) (emptym, h2) _ _ sub dis ev).
set g := (X in mapr X).
have fsg : supp g (names ((emptym, h2) : state)) by rewrite /g; solve_supp.
case: rs' / (restrP (names (ls, h1) `|` names ((emptym, h2) : state)) rs')
          Q_rs' ev => /= A [ls' h1'] dis'' sub' Q_rs' ev.
move: dis''; rewrite fdisjointUl=> /andP [dis1 dis2].
rewrite (maprE _ fsg) // /g /= /stateu /= unionm0.
rewrite namespE /= namesm0 fset0U in dis2.
have dis_h1' : names (domm h1') `#` names (domm h2).
  have := @eval_com_blocks (names (domm h2)) (ls, h1) c k dis.
  set P' := (X in pbind_res X).
  have fsP : supp P' (names (domm h2)) by rewrite /P'; solve_supp.
  have disA : names (domm h2) `#` A.
    by apply: fdisjointSl dis2; apply/names_fsubsetP; solve_supp.
  by rewrite ev pbind_resE (elimrT _ fsP).
exact: sc_lift Q_rs' (frame_R ind ph2 ev dis2) dis_h1'.
Qed.

Definition weak_triple P c Q :=
  forall s k,
    vars_c c `<=` domm s.1 ->
    P s ->
    if eval_com c s k is Done rs' then allr Q rs'
    else True.

Definition strong_separating_conjunction P Q s :=
  exists ls h1 h2,
    [/\ s = (ls, unionm h1 h2),
        P (ls, h1),
        Q (ls, h2) &
        names (ls, h1) `#` names (domm h2) ].

Local Infix "*>" := strong_separating_conjunction (at level 20).

Lemma ssc_lift P Q A ls h1 h2 :
  allr P (Restr A (ls, h1)) ->
  allr Q (Restr A (ls, h2)) ->
  names (ls, h1) `#` names (domm h2) ->
  allr (P *> Q) (Restr A (ls, unionm h1 h2)).
Proof.
move=> Ph1 Qh2 dis A12 s /Restr_eqP [π ids_π [_ <-]].
have dis' : names (domm h1) `#` names (domm h2).
  by apply: fdisjointSl dis; apply/names_fsubsetP; solve_supp.
have [dis_π1 dis_π2] := names_lift dis' ids_π.
exists (rename π ls), (rename π h1), (rename π h2).
rewrite renamepE /= (rename_funEV2 (unionm_eqvar _ _)); split=> //.
- by have := allr_rename Ph1 dis_π1; rewrite renamepE.
- by have := allr_rename Qh2 dis_π2; rewrite renamepE.
by rewrite -[(rename π ls, rename π h1)](renamepE π (ls, h1)) -!(rename_funEV (domm_eqvar _ _)) -!(rename_funEV (names_eqvar _)) -(rename_funEV2 (fdisjoint_eqvar _)) dis renameT.
Qed.

Lemma weak_frame_rule P Q R c :
  weak_triple P c Q ->
  ind_vars (mod_vars_c c) R ->
  weak_triple (P *> R) c (Q *> R).
Proof.
move=> t ind s k sub [ls [h1 [h2 [e ph1 ph2 dis]]]].
rewrite {}e {s} in sub *.
move/(_ (ls, h1) k sub ph1): t.
rewrite -{2}[ls]unionm0.
have dis': names (domm h1) `#` names (domm h2).
  by apply: fdisjointSl dis; apply/names_fsubsetP; solve_supp.
case ev: (eval_com c (ls, h1) k)=> [rs'| |] //=; first last.
- by rewrite (@frame_loop _ (ls, h1) (emptym, h2)).
- by rewrite (@frame_error _ (ls, h1) (emptym, h2)).
move=> Q_rs'; rewrite (@frame_ok _ (ls, h1) (emptym, h2) _ _ sub dis' ev).
set g := (X in mapr X).
have fsg : supp g (names ((emptym, h2) : state)) by rewrite /g; solve_supp.
case: rs' / (restrP (names (ls, h1) `|` names ((emptym, h2) : state)) rs')
          Q_rs' ev => /= A [ls' h1'] dis'' sub' Q_rs' ev.
move: dis''; rewrite fdisjointUl=> /andP [dis1 dis2].
rewrite (maprE _ fsg) // /g /= /stateu /= unionm0.
rewrite namespE /= namesm0 fset0U in dis2.
have dis_s1' : names (ls', h1') `#` names (domm h2).
  have: names (eval_com c (ls, h1) k) `<=` names (ls, h1).
    by apply/names_fsubsetP; solve_supp.
  rewrite ev namesresE namesrE fsubDset fsetUC => sub_names.
  apply: fdisjointSl sub_names _.
  rewrite fdisjointUl dis /= fdisjoint_sym.
  by apply: fdisjointSl dis2; apply/names_fsubsetP; solve_supp.
exact: ssc_lift Q_rs' (frame_R ind ph2 ev dis2) dis_s1'.
Qed.

End Separation.
