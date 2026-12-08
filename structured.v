From Stdlib Require Import String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype choice seq order ssrnum ssrint ssralg
  bigop.

From deriving Require Import deriving.
From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import nominal.

From memsafe Require Import basic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Structured.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.
Local Open Scope state_scope.

Notation locals := {fmap string -> value}.
Notation heap := {fmap ptr -> value}.
Notation state := (locals * heap)%type.

Implicit Types (ls : locals) (h : heap) (x : string) (s : state).
Implicit Types (A : {fset name}).

Definition bind_res (T S : decNominalOrdType)
  (f : T -[fs]-> result (restr S)) (rx : result (restr T)) :=
  match rx with
  | Done rx => elimr f rx
  | Error   => Error
  | NotYet  => NotYet
  end.

Global Instance bind_res_eqvar (T S : decNominalOrdType) :
  Equivariant (@bind_res T S).
Proof. solve_equivariant. Qed.

Definition pbind_res (T : decNominalOrdType) (P : T -[fs]-> Prop)
  (rx : result (restr T)) :=
  forall (rx' : restr T), rx = Done rx' -> elimr P rx'.

Lemma pbind_resE (T : decNominalOrdType) (P : T -[fs]-> Prop) (rx : restr T) :
  pbind_res P (Done rx) <-> elimr P rx.
Proof. by split; [move=> /(_ rx erefl)|move=> ? _ [<-]]. Qed.

Lemma hide_pbind_res (T : decNominalOrdType) A A' (P : T -[fs]-> Prop)
  (rx : result (restr T)) :
  supp P A -> A `#` A' -> pbind_res P (hide A' rx) <-> pbind_res P rx.
Proof.
case: rx => [rx| |] //= fs dis.
rewrite -[hide A' (Done rx)]/(Done (hide A' rx)) 2!pbind_resE.
by rewrite (elimr_hideT _ fs) // fdisjoint_sym.
Qed.

Lemma pbind_res_bind (T S : decNominalOrdType)
                     (P : T -[fs]-> Prop) (Q : S -[fs]-> Prop)
                     (f : T -[fs]-> result (restr S)) (rx : result (restr T)) :
  (forall x : T, P x -> pbind_res Q (f x)) ->
  pbind_res P rx ->
  pbind_res Q (bind_res f rx).
Proof.
move=> Pf; case: rx => [rx| |] //=.
have [A1 fs1] := nominalP P; have [A2 fs2] := nominalP Q.
have [A3 fs3] := nominalP f.
case/(restrP (A1 `|` A2 `|` A3)): rx => /= A4 x.
rewrite 2!fdisjointUl -andbA => /and3P [dis1 dis2 dis3] sub.
rewrite pbind_resE (elimrT _ fs1) // => Px.
rewrite (elimrE (Af := A3)) // (hide_pbind_res _ fs2) //.
exact: Pf.
Qed.

Lemma pbind_res_impl (T : decNominalOrdType) (P1 P2 : T -[fs]-> Prop) rx :
  (forall x : T, P1 x -> P2 x) ->
  pbind_res P1 rx -> pbind_res P2 rx.
Proof.
move=> P12; case: rx => [rx| |]; try by move=> _ ? e; discriminate e.
by move=> /pbind_resE H; apply/pbind_resE; exact: elimr_impl H.
Qed.

Global Instance eval_binop_eqvar : Equivariant eval_binop.
Proof. solve_equivariant. Qed.

(** Only the safe interpretation of casts is equivariant. *)
Global Instance eval_expr_eqvar : Equivariant (eval_expr true).
Proof.
apply/eqvarIf2 => π e ls; rewrite [rename π e]renameT.
elim: e => /= *; solve_rename_eq.
Qed.

Definition alloc_body x (n : nat) s (i : name) : restr state :=
  Restr fset0 (setm s.1 x (VPtr (i, 0 : int) n),
               unionm (mkblock i (nseq n (VNum 0))) s.2).

Global Instance alloc_body_eqvar : Equivariant alloc_body.
Proof. solve_equivariant. Qed.

(** One step of the evaluator, given the evaluator [rec] for the remaining
    steps. *)
Definition eval_step (rec : com -> state -[eq]-> result (restr state))
  c s : result (restr state) :=
    match c with
    | Assn x e =>
      Done (Restr fset0 (setm s.1 x (eval_expr true e s.1), s.2))

    | Load x e =>
      if eval_expr true e s.1 is VPtr p _ then
        if s.2 p is Some v then Done (Restr fset0 (setm s.1 x v, s.2))
        else Error
      else Error

    | Store e e' =>
      if eval_expr true e s.1 is VPtr p _ then
        if updm s.2 p (eval_expr true e' s.1) is Some h' then
          Done (Restr fset0 (s.1, h'))
        else Error
      else Error

    | Alloc x e =>
      if eval_expr true e s.1 is VNum (Posz n) then
        Done (new (fun[fs] i => alloc_body x n s i))
      else Error

    | Free e =>
      if eval_expr true e s.1 is VPtr p _ then
        if p.2 == 0 then
          if p.1 \in domm (currym s.2) then
            Done (Restr fset0
                    (s.1, filterm (fun (p' : ptr) _ => p'.1 != p.1) s.2))
          else Error
        else Error
      else Error

    | Skip => Done (Restr fset0 s)

    | Seq c1 c2 => bind_res (rec c2) (rec c1 s)

    | If e ct ce =>
      if eval_expr true e s.1 is VBool b then
        rec (if b then ct else ce) s
      else Error

    | While e c =>
      if eval_expr true e s.1 is VBool b then
        rec (if b then Seq c (While e c) else Skip) s
      else Error
    end.

(* solve_equivariant splits [eval_expr true] into [eval_expr] and [true]
   before looking for an instance, and [eval_expr] alone is not equivariant.
   Hide the partial application behind a constant. *)
Local Definition eval_safe := eval_expr true.
Local Instance eval_safe_eqvar : Equivariant eval_safe := eval_expr_eqvar.

Global Instance eval_step_eqvar rec c : Equivariant (eval_step rec c).
Proof.
have ? : Equivariant rec by solve_equivariant.
rewrite /eval_step -/eval_safe; solve_equivariant.
Qed.

Global Instance NotYet_fun_eqvar :
  Equivariant (fun _ : state => @NotYet (restr state)).
Proof. solve_equivariant. Qed.

Fixpoint eval_com_fun k : com -> state -[eq]-> result (restr state) :=
  if k is S k' then fun c => EqFun (eval_step_eqvar (eval_com_fun k') c)
  else fun _ => EqFun NotYet_fun_eqvar.

Definition eval_com c s k : result (restr state) := eval_com_fun k c s.

Arguments eval_com : simpl never.

Lemma eval_com0 c s : eval_com c s 0 = NotYet.
Proof. by []. Qed.

Lemma eval_comS c s k :
  eval_com c s k.+1 =
    match c with
    | Assn x e =>
      Done (Restr fset0 (setm s.1 x (eval_expr true e s.1), s.2))

    | Load x e =>
      if eval_expr true e s.1 is VPtr p _ then
        if s.2 p is Some v then Done (Restr fset0 (setm s.1 x v, s.2))
        else Error
      else Error

    | Store e e' =>
      if eval_expr true e s.1 is VPtr p _ then
        if updm s.2 p (eval_expr true e' s.1) is Some h' then
          Done (Restr fset0 (s.1, h'))
        else Error
      else Error

    | Alloc x e =>
      if eval_expr true e s.1 is VNum (Posz n) then
        Done (new (fun[fs] i => alloc_body x n s i))
      else Error

    | Free e =>
      if eval_expr true e s.1 is VPtr p _ then
        if p.2 == 0 then
          if p.1 \in domm (currym s.2) then
            Done (Restr fset0
                    (s.1, filterm (fun (p' : ptr) _ => p'.1 != p.1) s.2))
          else Error
        else Error
      else Error

    | Skip => Done (Restr fset0 s)

    | Seq c1 c2 => bind_res (eval_com_fun k c2) (eval_com c1 s k)

    | If e ct ce =>
      if eval_expr true e s.1 is VBool b then
        eval_com (if b then ct else ce) s k
      else Error

    | While e c =>
      if eval_expr true e s.1 is VBool b then
        eval_com (if b then Seq c (While e c) else Skip) s k
      else Error
    end.
Proof. by []. Qed.

Lemma eval_com_funE k c s : eval_com_fun k c s = eval_com c s k.
Proof. by []. Qed.

Global Instance eval_com_eqvar : Equivariant eval_com.
Proof.
apply/eqvarIf3 => π c s k; rewrite [rename π c]renameT [rename π k]renameT.
rewrite /eval_com; exact: rename_funEV (eqfunP (eval_com_fun k c)) π s.
Qed.

Lemma eval_com_vars s c k :
  mod_vars_c c `<=` domm s.1 ->
  pbind_res (fun[fs] s' : state => domm s'.1 = domm s.1) (eval_com c s k).
Proof.
have sub: forall (T : ordType) (x : T) (X : {fset T}),
            x \in X -> x |` X = X.
  by move=> T x X Px; apply/fsetUidPr; rewrite fsub1set.
elim: k s c => [|k IH] s c; first by rewrite eval_com0.
rewrite eval_comS.
case: c => [x e|x e|e e'|x e|e| |c1 c2|e c1 c2|e c] /=;
rewrite ?fsub1set ?fsubUset.
- by move=> Px; apply/pbind_resE; rewrite restrE0 /= domm_set sub.
- case: eval_expr => // p sz Px.
  case: getm=> [v|] //=; apply/pbind_resE; by rewrite restrE0 /= domm_set sub.
- case: eval_expr=> // p sz _.
  rewrite /updm; case: getm=> [v|] //= ; apply/pbind_resE; by rewrite restrE0.
- case: eval_expr => [|[n|]| |] // Px.
  set f := (X in new X); set P := (X in pbind_res X).
  have [Af fsf] := nominalP f; have [AP fsP] := nominalP P.
  move: (fresh _) (freshP (Af `|` AP)) => i.
  rewrite in_fsetU negb_or => /andP [i_f i_P].
  rewrite (newE fsf i_f) -[Done (hide _ _)]/(hide (fset1 i) (Done (f i))).
  rewrite (hide_pbind_res _ fsP) ?fdisjoints1 //.
  by apply/pbind_resE; rewrite restrE0 /= domm_set sub.
- case: eval_expr => // p sz.
  case: ifP=> // _; case: ifP=> //= in_h1 _.
  by apply/pbind_resE; rewrite restrE0.
- by move=> _; apply/pbind_resE; rewrite restrE0.
- case/andP=> /IH vars_c1 vars_c2.
  move: vars_c1; apply: pbind_res_bind.
  move=> /= s' ess'; move: vars_c2; rewrite -{1}ess' => /IH.
  apply: pbind_res_impl.
  by move=> /= ? ->.
- case: eval_expr=> // - b.
  by case/andP=> vars_c1 vars_c2; case: b; apply: IH.
case: eval_expr=> // - [] P; apply: IH; try by rewrite fsub0set.
by rewrite /= fsetUid.
Qed.

Lemma eval_com_blocks A s c k :
  names (domm s.2) `#` A ->
  pbind_res (fun[fs] s' : state => names (domm s'.2) `#` A) (eval_com c s k).
Proof.
elim: k s c => [|k IH] s c; first by rewrite eval_com0.
rewrite eval_comS.
case: c => [x e|x e|e e'|x e|e| |c1 c2|e c1 c2|e c] /=.
- by move=> dis; apply/pbind_resE; rewrite restrE0.
- case: eval_expr=> //= p sz; case: getm=> //= v dis.
  by apply/pbind_resE; rewrite restrE0.
- case: eval_expr=> //= p sz; rewrite /updm.
  case get_p: getm=> [v|] //= dis; apply/pbind_resE; rewrite restrE0 /= domm_set.
  suff/fsetUidPr ->: fset1 p `<=` domm s.2 by [].
  by rewrite fsub1set mem_domm get_p.
- case: eval_expr=> [| [n|] | |] //= dis.
  set f := (X in new X); set P := (X in pbind_res X).
  have [Af fsf] := nominalP f; have [AP fsP] := nominalP P.
  move: (fresh _) (freshP (Af `|` AP `|` A `|` names s)) => i.
  rewrite 3!in_fsetU 3!negb_or => /andP [/andP [/andP [i_f i_P] i_A] i_s].
  rewrite (newE fsf i_f) -[Done (hide _ _)]/(hide (fset1 i) (Done (f i))).
  rewrite (hide_pbind_res _ fsP) ?fdisjoints1 //.
  apply/pbind_resE; rewrite restrE0 /=.
  have {}dis: (i |` names (domm s.2)) `#` A.
    by rewrite fdisjointUl fdisjoint1s i_A.
  apply: fdisjointSl dis.
  rewrite domm_union namesfsU names_domm_mkblock !(fun_if, if_arg).
  by rewrite fset0U fsubset_refl fsubsetUr if_same.
- case: eval_expr=> //= p sz; case: ifP=> //= _; case: ifP=> //= _ dis.
  apply/pbind_resE; rewrite restrE0 /=; apply: fdisjointSl dis.
  by rewrite namesfs_subset // domm_filter.
- by move=> dis; apply/pbind_resE; rewrite restrE0.
- move=> dis; have := IH s c1 dis.
  apply: pbind_res_bind => s' /= dis'.
  exact: IH.
- by case: eval_expr=> // b; apply: IH.
- by case: eval_expr=> // b; apply: IH.
Qed.

Lemma bind_res_Restr k c A s :
  bind_res (eval_com_fun k c) (Done (Restr A s)) = hide A (eval_com c s k).
Proof. by rewrite /= (elimrE _ (eqfun_eqvar _)) ?fdisjoint0s. Qed.

Lemma elimr_eval_com k c A s :
  elimr (eval_com_fun k c) (Restr A s) = hide A (eval_com c s k).
Proof. exact: bind_res_Restr. Qed.

Lemma frame_ok c s1 s2 k rs :
  vars_c c `<=` domm s1.1 ->
  names (domm s1.2) `#` names (domm s2.2) ->
  eval_com c s1 k = Done rs ->
  eval_com c (s1 ∪ s2) k = Done (mapr (fun[fs] s => s ∪ s2) rs).
Proof.
set g := (fun[fs] s => s ∪ s2).
have fsg : supp g (names s2) by rewrite /g; solve_supp.
elim: k c s1 rs => [|k IH] c s1 rs; first by rewrite eval_com0.
rewrite !eval_comS.
case: c=> [x e|x e|e e'|x e|e| |c1 c2|e c1 c2|e c] /=;
rewrite ?fsubUset ?fsub1set.
- case/andP=> [x_in_vs sub] dis [<-] {rs}.
  by rewrite maprE0 eval_expr_unionm // setm_union.
- case/andP=> [x_in_vs sub] dis.
  rewrite eval_expr_unionm //; case: eval_expr=> //= p sz.
  rewrite unionmE; case get_p: getm=> [v|] //= [<-] {rs}.
  by rewrite maprE0 setm_union.
- case/andP=> [sub1 sub'] dis.
  rewrite !eval_expr_unionm //; case: eval_expr=> //= p sz.
  rewrite /updm unionmE; case: getm=> //= _ [<-] {rs}.
  by rewrite maprE0 setm_union.
- case/andP=> [x_in_vs sub] dis.
  rewrite eval_expr_unionm //; case: eval_expr=> [|[n|]| |] //= [<-] {rs}.
  set f2 := (X in Done (new X) = _); set f1 := (X in _ = Done (mapr _ (new X))).
  have [A1 fs1] := nominalP f1; have [A2 fs2] := nominalP f2.
  move: (fresh _) (freshP (A1 `|` A2 `|` names s2)) => i.
  rewrite 2!in_fsetU 2!negb_or => /andP [/andP [i1 i2] i3].
  rewrite (newE fs1 i1) (newE fs2 i2) -(hide_mapr _ fsg) ?fdisjoint1s //.
  rewrite /f1 /f2 /alloc_body /= maprE0 /=.
  by rewrite setm_union unionmA.
- move=> sub dis.
  rewrite !eval_expr_unionm //; case: eval_expr=> //= p sz.
  case: ifP=> //= _; rewrite !domm_curry domm_union imfsetU in_fsetU.
  case: ifP=> //= /imfsetP [p' in_h1 e_p] [<-] {rs}.
  rewrite maprE0 /= filterm_union ?fdisjoint_names_domm //.
  rewrite (_ : filterm _ s2.2 = s2.2) //.
  have {p' e_p} in_h1 : p.1 \in names (domm s1.2).
    by apply/namesfsP; exists p'=> //; rewrite e_p namespE in_fsetU namesnE in_fset1 eqxx.
  apply/eq_fmap=> p'; rewrite filtermE.
  case get: (s2.2 p')=> [v|] //=.
  have [e_p|] //= := altP (_ =P _).
  suffices in_h2 : p.1 \in names (domm s2.2).
    by move/fdisjointP/(_ _ in_h1): dis; rewrite in_h2.
  apply/namesfsP; exists p'; first by apply/dommP; eauto.
  by rewrite -e_p namespE in_fsetU namesnE in_fset1 eqxx.
- by move=> _ dis [<-] {rs}; rewrite maprE0.
- case/andP=> [sub1 sub2] dis.
  case ev_c1: (eval_com c1 s1 k) => [rs1| |] //.
  case/(restrP (names s1 `|` names s2)): rs1 ev_c1 => /= A s' dis' sub ev_c1.
  move: dis'; rewrite fdisjointUl => /andP [dis1 dis2].
  have dis2' : A `#` names s2 by rewrite fdisjoint_sym.
  rewrite (IH _ _ _ sub1 dis ev_c1) (maprE _ fsg) //.
  rewrite ?bind_res_Restr ?elimr_eval_com.
  case ev_c2: (eval_com c2 s' k) => [rs2| |] //= [<-] {rs}.
  rewrite (IH _ _ rs2) //= -?(hide_mapr _ fsg) //.
    have := @eval_com_vars s1 c1 k (fsubset_trans (mod_vars_c_subset c1) sub1).
    set P := (X in pbind_res X).
    have fsP : supp P (names s1) by rewrite /P; solve_supp.
    by rewrite ev_c1 pbind_resE (elimrT _ fsP) //= => ->.
  have := @eval_com_blocks (names (domm s2.2)) s1 c1 k dis.
  set P := (X in pbind_res X).
  have fsP : supp P (names s2) by rewrite /P; solve_supp.
  by rewrite ev_c1 pbind_resE (elimrT _ fsP).
- rewrite -andbA=> /and3P [sub_e sub_c1 sub_c2] dis_h1h2.
  rewrite eval_expr_unionm //; case: eval_expr=> //= b ev_if.
  by rewrite (IH _ _ rs) //; case: (b).
case/andP=> [sub_e sub_c] dis_h1h2.
rewrite eval_expr_unionm //; case: eval_expr=> //= b ev_if.
rewrite (IH _ _ rs) //; case: (b)=> //=; rewrite ?fsub0set //.
by rewrite !fsubUset sub_c sub_e.
Qed.

Lemma frame_loop c s1 s2 k :
  vars_c c `<=` domm s1.1 ->
  names (domm s1.2) `#` names (domm s2.2) ->
  eval_com c s1 k = NotYet ->
  eval_com c (s1 ∪ s2) k = NotYet.
Proof.
elim: k c s1 => [|k IH] c s1; first by rewrite !eval_com0.
rewrite !eval_comS.
case: c=> [x e|x e|e e'|x e|e| |c1 c2|e c1 c2|e c] //=;
rewrite ?fsubUset ?fsub1set.
- by case: eval_expr=> //= p; case: getm.
- by case: eval_expr=> //= p; case: updm.
- by case: eval_expr=> [|[n|]| |].
- by case: eval_expr=> //= p; do 2![case: ifP=> //= _].
- case/andP=> [c1_ls1 c2_ls2] dis_h1_h2.
  case ev_c1: (eval_com c1 s1 k) => [rs'| |] //=; last by rewrite IH.
  case/(restrP (names s1 `|` names s2)): rs' ev_c1 => /= A s1' disA subA ev_c1.
  move: disA; rewrite fdisjointUl=> /andP [disA1 disA2].
  rewrite (frame_ok _ _ ev_c1) //.
  set g := (X in mapr X).
  have fsg : supp g (names s2) by rewrite /g; solve_supp.
  have disA2' : A `#` names s2 by rewrite fdisjoint_sym.
  rewrite (maprE _ fsg) //.
  rewrite ?bind_res_Restr ?elimr_eval_com.
  case ev_c2: (eval_com c2 s1' k)=> //= _; rewrite IH //.
    have := @eval_com_vars s1 c1 k (fsubset_trans (mod_vars_c_subset c1) c1_ls1).
    set P := (X in pbind_res X).
    have fsP : supp P (names s1) by rewrite /P; solve_supp.
    by rewrite ev_c1 pbind_resE (elimrT _ fsP) //= => ->.
  have := @eval_com_blocks (names (domm s2.2)) s1 c1 k dis_h1_h2.
  set P := (X in pbind_res X).
  have fsP : supp P (names s2) by rewrite /P; solve_supp.
  by rewrite ev_c1 pbind_resE (elimrT _ fsP).
- rewrite -andbA => /and3P [e_ls1 c1_ls1 c2_ls2] dis_h1_h2.
  rewrite eval_expr_unionm //=; case: eval_expr=> //= b ev_if.
  by rewrite IH //; case: (b).
case/andP=> [e_ls1 c_ls1] dis_h1_h2; rewrite eval_expr_unionm //.
case: eval_expr=> //= b ev_while.
by rewrite IH //; case: (b)=> //=; rewrite ?fsub0set // !fsubUset e_ls1 c_ls1.
Qed.

Lemma get_mem_dis e s1 h2 p sz :
  names s1 `#` names (domm h2) ->
  eval_expr true e s1.1 = VPtr p sz ->
  h2 p = None.
Proof.
move=> dis eval_e; case get_p: (h2 p)=> [v|] //.
move: (eval_expr_names true s1.1 e); rewrite eval_e namesvE.
have inNh2: p.1 \in names (domm h2).
  apply/namesfsP; exists p; first by rewrite mem_domm get_p.
  by rewrite namespE in_fsetU namesnE in_fset1 eqxx.
rewrite fsub1set => inNls1.
have inNs1: p.1 \in names s1 by rewrite namespE in_fsetU inNls1.
by move/fdisjointP/(_ _ inNs1): dis; rewrite inNh2.
Qed.

Lemma frame_error c s1 s2 k :
  vars_c c `<=` domm s1.1 ->
  names s1 `#` names (domm s2.2) ->
  eval_com c s1 k = Error ->
  eval_com c (s1 ∪ s2) k = Error.
Proof.
elim: k c s1 => [|k IH] c s1; first by rewrite !eval_com0.
rewrite !eval_comS.
case: c=> [x e|x e|e e'|x e|e| |c1 c2|e c1 c2|e c] //=;
rewrite ?fsubUset ?fsub1set.
- case/andP=> [x_ls1 e_ls1] dis_s1_h2.
  rewrite eval_expr_unionm //; case ev_e: eval_expr=> [| |p|] //=.
  by rewrite unionmE (get_mem_dis dis_s1_h2 ev_e); case: getm.
- case/andP=> [e_ls1 e'_ls1] dis_s1_h2.
  rewrite eval_expr_unionm //; case ev_e: eval_expr=> [| |p|] //=.
  rewrite /updm unionmE (get_mem_dis dis_s1_h2 ev_e).
  by case: getm.
- case/andP=> [x_ls1 e_ls1] dis_s1_h2.
  by rewrite eval_expr_unionm //; case ev_e: eval_expr=> [|[n|]| |] //=.
- move=> e_ls1 dis_s1_h2.
  rewrite eval_expr_unionm //; case ev_e: eval_expr=> [| |p|] //=.
  case: ifP=> //= _; rewrite !domm_curry domm_union imfsetU in_fsetU.
  case: ifP=> //= _ _; case: ifP=> //= /imfsetP /= [p' in_h2 e_p].
  move: (eval_expr_names true s1.1 e); rewrite ev_e namesvE fsub1set.
  move=> in_ls1; have in_Nh2 : p'.1 \in names (domm s2.2).
    apply/namesfsP; exists p'=> //.
    by rewrite namespE in_fsetU namesnE in_fset1 eqxx.
  move: dis_s1_h2; rewrite fdisjoint_sym=> /fdisjointP/(_ _ in_Nh2).
  by rewrite namespE in_fsetU -e_p in_ls1.
- case/andP=> [c1_ls1 c2_ls2] dis_s1_h2.
  case ev_c1: (eval_com c1 s1 k)=> [rs'| |] //=; last by rewrite IH.
  have dis_h : names (domm s1.2) `#` names (domm s2.2).
    by apply: fdisjointSl dis_s1_h2; apply/names_fsubsetP; solve_supp.
  rewrite (frame_ok c1_ls1 dis_h ev_c1).
  set g := (X in mapr X).
  have fsg : supp g (names s2) by rewrite /g; solve_supp.
  case/(restrP (names s1 `|` names s2)): rs' ev_c1=> A s1' dis' _ ev_c1.
  move: dis'; rewrite fdisjointUl=> /andP [dis_s1_A dis_s2_A].
  have dis_s2_A' : A `#` names s2 by rewrite fdisjoint_sym.
  rewrite (maprE _ fsg) // ?bind_res_Restr ?elimr_eval_com.
  case ev_c2: (eval_com c2 s1' k)=> //= _; rewrite IH //.
    have := @eval_com_vars s1 c1 k (fsubset_trans (mod_vars_c_subset c1) c1_ls1).
    set P := (X in pbind_res X).
    have fsP : supp P (names s1) by rewrite /P; solve_supp.
    by rewrite ev_c1 pbind_resE (elimrT _ fsP) //= => ->.
  have: names (eval_com c1 s1 k) `<=` names s1.
    by apply/names_fsubsetP; solve_supp.
  rewrite ev_c1 namesresE namesrE fsubDset => sub_s1'.
  apply: fdisjointSl; first exact: sub_s1'.
  rewrite fdisjointUl dis_s1_h2 andbT.
  apply: fdisjointSr dis_s2_A'.
  by apply/names_fsubsetP; solve_supp.
- case/andP=> [/andP [e_ls1 c1_ls1] c2_ls2] dis_s1_h2.
  rewrite eval_expr_unionm //; case: eval_expr=> //= b ev_if.
  by rewrite IH //; case: (b).
case/andP=> [e_ls1 c_ls1] dis_s1_h2.
rewrite eval_expr_unionm //; case: eval_expr=> //= b ev_if.
by rewrite IH // !fun_if if_arg /= !fsubUset c_ls1 e_ls1 fsub0set if_same.
Qed.

Corollary noninterference s1 s21 rs' s22 c k :
  vars_c c `<=` domm s1.1 ->
  names s1 `#` names (domm s21.2) ->
  names (domm s1.2) `#` names (domm s22.2) ->
  eval_com c (s1 ∪ s21) k = Done rs' ->
  exists rs1',
    [/\ eval_com c s1 k = Done rs1',
        rs' = mapr (fun[fs] s => s ∪ s21) rs1' &
        eval_com c (s1 ∪ s22) k =
        Done (mapr (fun[fs] s => s ∪ s22) rs1')].
Proof.
move=> sub dis1 dis2 eval_c.
have dis1' : names (domm s1.2) `#` names (domm s21.2).
  by apply: fdisjointSl dis1; apply/names_fsubsetP; solve_supp.
case eval_c': (eval_com c s1 k) => [rs1'| |] //=.
- exists rs1'; split; eauto.
    by move: eval_c; rewrite (frame_ok sub dis1' eval_c') => - [<-].
  exact: frame_ok.
- by rewrite (frame_error sub dis1 eval_c') in eval_c.
by rewrite (frame_loop sub dis1' eval_c') in eval_c.
Qed.

Lemma eval_basic_restr c s k :
  exists A,
    eval_com c s k =
    match basic.eval_com true c s k with
    | Done s' => Done (Restr A s')
    | Error => Error
    | NotYet => NotYet
    end.
Proof.
elim: k s c => [|k IH] s c; first by exists fset0; rewrite eval_com0.
rewrite eval_comS /=.
case: c => [x e|x e|e e'|x e|e| |c1 c2|e c1 c2|e c] //=.
- by exists fset0.
- by exists fset0; case: eval_expr=> //= p; case: getm.
- by exists fset0; case: eval_expr=> //= p; case: updm.
- exists (fset1 (fresh (names s))).
  case: eval_expr=> [|[n|] | |] //=.
  set f := (X in new X).
  have fsf : supp f (names s) by rewrite /f; solve_supp.
  rewrite (newE fsf (freshP _)) /= /alloc_body; congr Done.
  by apply: etrans (hiderE _ _ _) _; rewrite fsetU0.
- exists fset0.
  case: eval_expr=> //= p; case: ifP=> //= _.
  by case: ifP.
- by exists fset0.
- have [A ->] := IH s c1.
  case: basic.eval_com => [s'| |]; try by exists A.
  have [A' e] := IH s' c2.
  exists (A `|` A'); rewrite ?bind_res_Restr ?elimr_eval_com e.
  case: basic.eval_com=> //= s''; congr Done; exact: hiderE.
- case: eval_expr; try by exists fset0.
  by case; apply: IH.
case: eval_expr; try by exists fset0.
by case; apply: IH.
Qed.

Lemma mod_vars_cP s rs' c x k :
  eval_com c s k = Done rs' ->
  x \notin mod_vars_c c ->
  mapr (fun[fs] s : state => s.1 x) rs' = Restr fset0 (s.1 x).
Proof.
set f := (X in mapr X).
have fsf : supp f fset0 by rewrite /f; solve_supp.
have fE : forall s, f s = s.1 x by [].
clearbody f.
elim: k s c rs' => [|k IH] s c rs'; first by rewrite eval_com0.
rewrite eval_comS.
case: c => [x' e|x' e|e e'|x' e|e| |c1 c2|e c1 c2|e c] //=;
rewrite ?in_fset1.
- by move=> [<-]; rewrite maprE0 fE /= setmE => /negbTE ->.
- case: eval_expr=> //= p sz; case: getm=> //= v [<-].
  by rewrite maprE0 fE /= setmE => /negbTE ->.
- case: eval_expr=> //= p sz; case: updm=> //= h' [<-].
  by rewrite maprE0 fE.
- case: eval_expr=> [|[n|]| |] //= [<-].
  set g := (X in new X); have [Ag fsg] := nominalP g.
  move: (fresh _) (freshP (Ag `|` names s)) => i.
  rewrite in_fsetU negb_or => /andP [i_g i_s].
  rewrite (newE fsg i_g) -(hide_mapr _ fsf) ?fdisjoints0 //.
  rewrite /g /= maprE0 fE /= setmE => /negbTE ->.
  rewrite hideD // namesrE fsetD0 fdisjoint1s.
  have sub : names (s.1 x) `<=` names s by apply/names_fsubsetP; solve_supp.
  by apply: contra i_s; apply: (fsubsetP sub).
- case: eval_expr=> // p sz; case: ifP => // _; case: ifP=> // _ [<-].
  by rewrite maprE0 fE.
- by move=> [<-] _; rewrite maprE0 fE.
- case ev1: (eval_com c1 s k)=> [rs''| |] //=.
  case/(restrP fset0): rs'' ev1 => /= A s'' _ sub ev1.
  rewrite ?bind_res_Restr ?elimr_eval_com.
  case ev2: (eval_com c2 s'' k)=> [rs''| |] //= [<-] {rs'}.
  rewrite in_fsetU => /norP [nin1 nin2].
  rewrite -(hide_mapr _ fsf) ?fdisjoints0 // (IH _ _ _ ev2 nin2).
  rewrite -(IH _ _ _ ev1 nin1) (maprE _ fsf) ?fdisjoint0s // fE.
  by apply: etrans (hiderE _ _ _) _; rewrite fsetU0.
- rewrite in_fsetU; case: eval_expr=> // b ev /norP [nin1 nin2].
  by apply: IH; eauto; case: (b).
- case: eval_expr=> // b ev nin.
  apply: IH; eauto.
  by case: (b); rewrite ?in_fset0 //= fsetUid.
Qed.

End Structured.
