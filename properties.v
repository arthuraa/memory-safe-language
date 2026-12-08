From Stdlib Require Import String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype choice seq order ssrnum ssrint ssralg
  bigop.
From deriving Require Import deriving.
From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import nominal.

From memsafe Require Import basic.

From memsafe Require structured.

Module str := structured.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Properties.

Local Open Scope fset_scope.
Local Open Scope state_scope.

Local Notation locals := {fmap string -> value}.
Local Notation heap := {fmap ptr -> value}.
Local Notation state := (locals * heap)%type.

Implicit Type (e : expr) (c : com) (ls : locals) (h : heap)
              (s : state) (π : {fperm name}) (v : value).

Definition vars_s s := domm s.1.

Definition objs s := names (domm s.2).

Global Instance vars_s_eqvar : Equivariant vars_s.
Proof. rewrite /vars_s; solve_equivariant. Qed.

Global Instance objs_eqvar : Equivariant objs.
Proof. rewrite /objs; solve_equivariant. Qed.

Lemma objs_names s : objs s `<=` names s.
Proof. by apply/names_fsubsetP; rewrite /objs; solve_supp. Qed.

Lemma objsU s1 s2 : objs (s1 ∪ s2) = objs s1 `|` objs s2.
Proof.
case: s1 s2=> /= [ls1 h1] [ls2 h2].
by rewrite /stateu /objs /= domm_union namesfsU.
Qed.

Lemma names_stateu s1 s2 :
  vars_s s1 `#` vars_s s2 ->
  objs s1 `#` objs s2 ->
  names (s1 ∪ s2) = names s1 `|` names s2.
Proof.
case: s1 s2 => /= [ls1 h1] [ls2 h2].
rewrite /vars_s /objs /stateu !namespE /= => dis_v dis_o.
rewrite namesm_union_disjoint // namesm_union_disjoint.
  by apply: fdisjoint_names_domm.
rewrite 2!fsetUA; congr fsetU.
by rewrite -2!fsetUA [_ `|` names h1]fsetUC.
Qed.

Lemma renaming π s c k :
  exists π',
    eval_com true c (rename π s) k =
    rename π' (eval_com true c s k).
Proof.
have [A1 eA1] := str.eval_basic_restr c s k.
have [A2 eA2] := str.eval_basic_restr c (rename π s) k.
move: eA2; rewrite -[c](renameT π) -[k](renameT π).
rewrite -(rename_funEV3 str.eval_com_eqvar) {}eA1.
case: eval_com => [s1'| |]; case: eval_com => //;
try by exists 1%fperm; rewrite rename1.
move=> s2'; rewrite renameresE (rename_funEV2 (Restr_eqvar _)).
case=> /Restr_eqP [π' _ [_ <-]].
by exists (π' * π)%fperm; rewrite renameresE renameA.
Qed.

Theorem frame_ok s1 s1' s2 c k :
  vars_c c `<=` vars_s s1 ->
  vars_s s1 `#` vars_s s2 -> (* This should not be necessary *)
  objs s1 `#` objs s2 ->
  eval_com true c s1 k = Done s1' ->
  exists2 π,
    eval_com true c (s1 ∪ s2) k = Done (rename π s1' ∪ s2)
    & objs (rename π s1') `#` objs s2.
Proof.
move=> sub dis_v dis_o ev.
have [A] := str.eval_basic_restr c s1 k; rewrite ev => ev'.
have ev'' := str.frame_ok sub dis_o ev'.
have [A'] := str.eval_basic_restr c (s1 ∪ s2) k.
rewrite ev''; case: eval_com=> // s' [] es'.
(* Choose a representation of the result whose bound names are fresh. *)
move: ev' ev'' es'.
case/(restrP (names s1 `|` names s2)) eA: (Restr A s1') => [A0 s1'' dis0 _].
rewrite fdisjointUl in dis0; case/andP: dis0 => dis01 dis02.
move=> ev' _.
set g := (X in mapr X).
have fsg : supp g (names s2) by rewrite /g; solve_supp.
rewrite (maprE _ fsg) //= => e'.
(* The variables and objects of the intermediate state *)
have vars_s1'' : vars_s s1'' = vars_s s1.
  have := @str.eval_com_vars s1 c k (fsubset_trans (mod_vars_c_subset c) sub).
  set P := (X in str.pbind_res X).
  have fsP : supp P (names s1) by rewrite /P; solve_supp.
  by rewrite ev' str.pbind_resE (elimrT _ fsP).
have objs_s1'' : objs s1'' `#` objs s2.
  have := @str.eval_com_blocks (objs s2) s1 c k dis_o.
  set P := (X in str.pbind_res X).
  have fsP : supp P (names s2) by rewrite /P; solve_supp.
  by rewrite ev' str.pbind_resE (elimrT _ fsP).
case/Restr_eqP: eA => [π1 _ [_ e1]].
case/Restr_eqP: e' => [π2 dis_π2 [_ e2]].
have e_s2 : rename π2 s2 = s2.
  rewrite names_stateu ?vars_s1'' // fsetDUl fdisjointUr in dis_π2.
  have e : names s2 `\` A0 = names s2 by apply/fsetDidPl.
  by case/andP: dis_π2 => _; rewrite e; apply: renameJ.
exists (π2 * π1)%fperm.
  by rewrite -renameA e1 -e2 (rename_funEV2 stateu_eqvar) e_s2.
rewrite -renameA e1 -e_s2 -(rename_funEV objs_eqvar) -(rename_funEV objs_eqvar).
by rewrite -(rename_funEV2 (fdisjoint_eqvar _)) objs_s1'' renameT.
Qed.

Theorem frame_loop s1 s2 c k :
  fsubset (vars_c c) (vars_s s1) ->
  fdisjoint (objs s1) (objs s2) ->
  eval_com true c s1 k = NotYet ->
  eval_com true c (s1 ∪ s2) k = NotYet.
Proof.
move=> sub dis ev.
have [A] := str.eval_basic_restr c s1 k; rewrite ev {A}.
move=> ev'.
have ev'' := str.frame_loop sub dis ev'.
have [A] := str.eval_basic_restr c (s1 ∪ s2) k.
by rewrite ev''; case: eval_com.
Qed.

Theorem frame_error s1 s2 c k :
  fsubset (vars_c c) (vars_s s1) ->
  fdisjoint (names s1) (objs s2) ->
  eval_com true c s1 k = Error ->
  eval_com true c (s1 ∪ s2) k = Error.
Proof.
move=> sub dis ev.
have [A] := str.eval_basic_restr c s1 k; rewrite ev {A}.
move=> ev'.
have ev'' := str.frame_error sub dis ev'.
have [A] := str.eval_basic_restr c (s1 ∪ s2) k.
by rewrite ev''; case: eval_com.
Qed.

Corollary noninterference s1 s21 s' s22 c k :
  fsubset (vars_c c) (vars_s s1) ->
  fdisjoint (vars_s s1) (vars_s s21) -> (* Same applies here *)
  fdisjoint (vars_s s1) (vars_s s22) -> (* And here *)
  fdisjoint (names s1) (objs s21) ->
  fdisjoint (objs s1) (objs s22) ->
  eval_com true c (s1 ∪ s21) k = Done s' ->
  exists s1' π1 π2,
    [/\ eval_com true c s1 k = Done s1',
        s' = rename π1 s1' ∪ s21,
        fdisjoint (objs (rename π1 s1')) (objs s21),
        eval_com true c (s1 ∪ s22) k = Done (rename π2 s1' ∪ s22) &
        fdisjoint (objs (rename π2 s1')) (objs s22) ].
Proof.
move=> sub dis_v1 dis_v2 dis_o1 dis_o2 eval_c.
have dis_o1' : objs s1 `#` objs s21.
  apply: fdisjointSl; last exact: dis_o1.
  exact: objs_names.
case eval_c': (eval_com true c s1 k) => [s1'| |] //=.
- exists s1'.
  have [π1 eπ1 disπ1] := frame_ok sub dis_v1 dis_o1' eval_c'.
  exists π1; move: eπ1; rewrite eval_c => - [->].
  have [π2 eπ2 disπ2] := frame_ok sub dis_v2 dis_o2 eval_c'.
  by exists π2; split.
- by rewrite (frame_error sub dis_o1 eval_c') in eval_c.
by rewrite (frame_loop sub _ eval_c') // in eval_c.
Qed.

End Properties.
