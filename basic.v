From Stdlib Require Import String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype choice seq ssrint.

From deriving Require Import deriving.
From extructures Require Import ord.

HB.instance Definition _ : hasOrd int := PcanHasOrd (@pickleK int).

From mathcomp Require Import order ssrnum ssralg bigop.
From extructures Require Import fset fmap fperm.

From nominal Require Import nominal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Declare Scope state_scope.

HB.instance Definition _ := isTrivialNominal.Build int.
HB.instance Definition _ := TrivialNominal_isRestriction.Build int.

Inductive binop : Type :=
| Add | Mul | Sub | Eq | Leq | And | Or.

Definition binop_indDef := [indDef for binop_rect].
Canonical binop_indType := IndType binop binop_indDef.
Definition binop_hasDecEq := [derive hasDecEq for binop].
HB.instance Definition _ := binop_hasDecEq.
Definition binop_hasChoice := [derive hasChoice for binop].
HB.instance Definition _ := binop_hasChoice.
Definition binop_hasOrd := [derive hasOrd for binop].
HB.instance Definition _ := binop_hasOrd.
HB.instance Definition _ := isTrivialNominal.Build binop.

Inductive expr :=
| Var of string
| Bool of bool
| Num of int
| Binop of binop & expr & expr
| Neg of expr
| ENil
| Offset of expr
| Size of expr
| Cast of expr.

Definition expr_indDef := [indDef for expr_rect].
Canonical expr_indType := IndType expr expr_indDef.
Definition expr_hasDecEq := [derive hasDecEq for expr].
HB.instance Definition _ := expr_hasDecEq.
Definition expr_hasChoice := [derive hasChoice for expr].
HB.instance Definition _ := expr_hasChoice.
Definition expr_hasOrd := [derive hasOrd for expr].
HB.instance Definition _ := expr_hasOrd.
HB.instance Definition _ := isTrivialNominal.Build expr.

Inductive com : Type :=
| Assn of string & expr
| Load of string & expr
| Store of expr & expr
| Alloc of string & expr
| Free of expr
| Skip
| Seq of com & com
| If of expr & com & com
| While of expr & com.

Definition com_indDef := [indDef for com_rect].
Canonical com_indType := IndType com com_indDef.
Definition com_hasDecEq := [derive hasDecEq for com].
HB.instance Definition _ := com_hasDecEq.
Definition com_hasChoice := [derive hasChoice for com].
HB.instance Definition _ := com_hasChoice.
Definition com_hasOrd := [derive hasOrd for com].
HB.instance Definition _ := com_hasOrd.
HB.instance Definition _ := isTrivialNominal.Build com.

(** Type of pointers. [name] corresponds to an atom, in the nominal set
    sense. *)
Definition ptr := (name * int)%type.

(** Pointers values contain an additional immutable size field, initialized at
    allocation time. *)
Inductive value :=
| VBool of bool
| VNum  of int
| VPtr  of ptr & int
| VNil.

Definition value_indDef := [indDef for value_rect].
Canonical value_indType := IndType value value_indDef.
Definition value_hasDecEq := [derive hasDecEq for value].
HB.instance Definition _ := value_hasDecEq.
Definition value_hasChoice := [derive hasChoice for value].
HB.instance Definition _ := value_hasChoice.
Definition value_hasOrd := [derive hasOrd for value].
HB.instance Definition _ := value_hasOrd.
Definition value_hasIndDecNominal := [derive hasIndDecNominal for value].
HB.instance Definition _ := value_hasIndDecNominal.

Section Basic.

Local Open Scope fset_scope.

Lemma renamevE pm v :
  rename pm v =
  match v with
  | VBool b => VBool b
  | VNum n => VNum n
  | VPtr p sz => VPtr (rename pm p) sz
  | VNil => VNil
  end.
Proof. by case: v. Qed.

Lemma namesvE v :
  names v =
  match v with
  | VPtr p _ => fset1 p.1
  | _ => fset0
  end.
Proof.
case: v=> [b|k|[i k] sz|] //.
- by rewrite (_ : names (VBool b) = names b `|` fset0) // namesT fsetU0.
- by rewrite (_ : names (VNum k) = names k `|` fset0) // namesT fsetU0.
rewrite (_ : names (VPtr (i, k) sz) = names (i, k) `|` (names sz `|` fset0)) //.
by rewrite namespE /= namesnE !namesT !fsetU0.
Qed.

Global Instance VBool_eqvar : Equivariant VBool.
Proof. solve_equivariant. Qed.

Global Instance VNum_eqvar : Equivariant VNum.
Proof. solve_equivariant. Qed.

Global Instance VPtr_eqvar : Equivariant VPtr.
Proof. solve_equivariant. Qed.

Global Instance VNil_eqvar : Equivariant VNil.
Proof. solve_equivariant. Qed.

Notation locals := {fmap string -> value}.
Notation heap := {fmap ptr -> value}.

Implicit Types (ls : locals) (h : heap) (s : locals * heap).

Definition mkblock (b : name) vs : heap :=
  uncurrym (setm emptym b
                 (mkfmapfp (fun i => if i is Posz n then
                                       Some (nth VNil vs n)
                                     else None)
                           (fset [seq Posz n | n <- iota 0 (size vs)]))).

Lemma mkblockE p b vs :
  mkblock b vs p =
  if p.1 == b then
    if p.2 is Posz n then
      if n < size vs then Some (nth VNil vs n)
      else None
    else None
  else None.
Proof.
rewrite /mkblock uncurrymE setmE.
case: ifP=> //= _; rewrite mkfmapfpE in_fset.
case: p.2=> [n|n] /=.
  have inj : injective Posz by move=> ?? [].
  by rewrite (mem_map inj) mem_iota leq0n add0n.
by case: ifP.
Qed.

Global Instance mkblock_eqvar : Equivariant mkblock.
Proof.
apply/eqvarIf2 => s b vs; apply/eq_fmap => p.
rewrite renamemE !mkblockE; case: p => [i k] /=.
rewrite [rename s^-1%fperm k]renameT -(inj_eq (@rename_inj _ s)) renameKV.
case: (i == rename s b) => //; case: k => // n.
rewrite renamesE size_map; case: ifP => // n_vs.
by rewrite renameoE /= (nth_map VNil).
Qed.

Definition eval_binop b v1 v2 :=
  match b, v1, v2 with
  | Add, VNum n1, VNum n2 => VNum (n1 + n2)
  | Add, VPtr p sz, VNum n
  | Add, VNum n, VPtr p sz => VPtr (p.1, p.2 + n) sz
  | Add, _, _ => VNil
  | Sub, VNum n1, VNum n2 => VNum (n1 - n2)
  | Sub, VPtr p sz, VNum n => VPtr (p.1, p.2 - n) sz
  | Sub, _, _ => VNil
  | Mul, VNum n1, VNum n2 => VNum (n1 * n2)
  | Mul, _, _ => VNil
  | Eq, _, _ => VBool (v1 == v2)
  | Leq, VNum n1, VNum n2 => VBool (n1 <= n2)
  | Leq, _, _ => VNil
  | And, VBool b1, VBool b2 => VBool (b1 && b2)
  | And, _, _ => VNil
  | Or, VBool b1, VBool b2 => VBool (b1 || b2)
  | Or, _, _ => VNil
  end%R.

(** Function [eval_expr] computes the value of an expression [e] given a local
store [ls]. It takes an additional argument [cast] which determines how the cast
operator is interpreted: when [cast = true], cast is just the identity; when
[cast = false], cast converts the block identifier to an integer. *)

Fixpoint eval_expr cast e ls :=
  match e with
  | Var x => odflt VNil (ls x)
  | Bool b => VBool b
  | Num n => VNum n
  | Binop b e1 e2 => eval_binop b (eval_expr cast e1 ls) (eval_expr cast e2 ls)
  | ENil => VNil
  | Neg e =>
    if eval_expr cast e ls is VBool b then VBool (~~ b)
    else VNil
  | Offset e =>
    if eval_expr cast e ls is VPtr p _ then VNum p.2 else VNil
  | Size e =>
    if eval_expr cast e ls is VPtr _ sz then VNum sz else VNil
  | Cast e =>
    let v := eval_expr cast e ls in
    if cast then v
    else if eval_expr cast e ls is VPtr p _ then VNum (val p.1) else VNil
  end.

Section Result.

Variable T : Type.

(** Type of results of computations. [Done x] indicates that a
computation successfully terminated, returning [x] as a
result. [Error] indicates that an error occurred. [NotYet] indicates
that the computation ran for too many steps and couldn't complete. *)

Inductive result :=
| Done of T
| Error
| NotYet.

Definition sum_of_result r :=
  match r with
  | Done x => inl x
  | Error => inr true
  | NotYet => inr false
  end.

Definition result_of_sum r :=
  match r with
  | inl x => Done x
  | inr true => Error
  | inr false => NotYet
  end.

Lemma sum_of_resultK : cancel sum_of_result result_of_sum.
Proof. by case. Qed.
Lemma result_of_sumK : cancel result_of_sum sum_of_result.
Proof. by do ![case=>//]. Qed.

Definition result_of_option r :=
  if r is Some x then Done x else Error.

End Result.

Arguments Error {_}.
Arguments NotYet {_}.

Definition result_indDef T := [indDef for @result_rect T].
Canonical result_indType T := IndType (result T) (result_indDef T).
Definition result_hasDecEq (T : eqType) := [derive hasDecEq for result T].
HB.instance Definition _ (T : eqType) := result_hasDecEq T.
Definition result_hasChoice (T : choiceType) := [derive hasChoice for result T].
HB.instance Definition _ (T : choiceType) := result_hasChoice T.
Definition result_hasOrd (T : ordType) := [derive hasOrd for result T].
HB.instance Definition _ (T : ordType) := result_hasOrd T.
Definition result_hasIndDecNominal (T : decNominalType) :=
  [derive hasIndDecNominal for result T].
HB.instance Definition _ (T : decNominalType) := result_hasIndDecNominal T.

Section Nominal.

Variable T : decNominalType.

Global Instance Done_eqvar : Equivariant (@Done T).
Proof. solve_equivariant. Qed.

Global Instance Error_eqvar : Equivariant (@Error T).
Proof. solve_equivariant. Qed.

Global Instance NotYet_eqvar : Equivariant (@NotYet T).
Proof. solve_equivariant. Qed.

Lemma renameresE pm (r : result T) :
  rename pm r =
  match r with
  | Done x => Done (rename pm x)
  | Error => Error
  | NotYet => NotYet
  end.
Proof. by case: r. Qed.

Lemma namesresE (r : result T) :
  names r = if r is Done x then names x else fset0.
Proof.
case: r=> [x| |] //.
by rewrite (_ : names (Done x) = names x `|` fset0) // fsetU0.
Qed.

End Nominal.

Section Restriction.

Variable T : restrType.

Definition hide_result A (r : result T) :=
  match r with
  | Done x => Done (hide A x)
  | Error => Error
  | NotYet => NotYet
  end.

Lemma hide_result_eqvar : Equivariant hide_result.
Proof. solve_equivariant. Qed.

Lemma hide_resultI A r : hide_result A r = hide_result (A `&` names r) r.
Proof. by case: r => [x| |] //=; rewrite namesresE -hideI. Qed.

Lemma hide_resultU A1 A2 r :
  hide_result A1 (hide_result A2 r) = hide_result (A1 `|` A2) r.
Proof. by case: r => [x| |] //=; rewrite hideU. Qed.

Lemma hide_result0 r : hide_result fset0 r = r.
Proof. by case: r => [x| |] //=; rewrite hide0. Qed.

Lemma hide_resultP A r : A `#` names (hide_result A r).
Proof. by case: r => [x| |]; rewrite namesresE ?hideP ?fdisjoints0. Qed.

HB.instance Definition _ :=
  DecNominal_isRestriction.Build (result T) hide_result_eqvar
    hide_resultI hide_resultU hide_result0 hide_resultP.

End Restriction.

Fixpoint eval_com cast c s k : result (locals * heap) :=
  if k is S k' then
    match c with
    | Assn x e =>
      Done (setm s.1 x (eval_expr cast e s.1), s.2)

    | Load x e =>
      if eval_expr cast e s.1 is VPtr p _ then
        if s.2 p is Some v then Done (setm s.1 x v, s.2)
        else Error
      else Error

    | Store e e' =>
      if eval_expr cast e s.1 is VPtr p _ then
        if updm s.2 p (eval_expr cast e' s.1) is Some h' then Done (s.1, h')
        else Error
      else Error

    | Alloc x e =>
      if eval_expr cast e s.1 is VNum (Posz n) then
        Done (let i := fresh (names s) in
              (setm s.1 x (VPtr (i, 0 : int) n),
               unionm (mkblock i (nseq n (VNum 0))) s.2))
      else Error

    | Free e =>
      if eval_expr cast e s.1 is VPtr p _ then
        if p.2 == 0 then
          if p.1 \in domm ((@currym _ _ _ : heap -> _) s.2) then
            Done (s.1, filterm (fun (p' : ptr) _ => p'.1 != p.1) s.2)
          else Error
        else Error
      else Error

    | Skip => Done s

    | Seq c1 c2 =>
      match eval_com cast c1 s k' with
      | Done s' => eval_com cast c2 s' k'
      | Error => Error
      | NotYet => NotYet
      end

    | If e ct ce =>
      if eval_expr cast e s.1 is VBool b then
        eval_com cast (if b then ct else ce) s k'
      else Error

    | While e c =>
      if eval_expr cast e s.1 is VBool b then
        eval_com cast (if b then Seq c (While e c) else Skip) s k'
      else Error
    end
  else NotYet.

Section Monotonicity.

(** The semantics defined as a function is consistent, in the sense
that increasing the maximum number of steps it can run for can only
cause it to produce a better result. *)

Definition refine_result (T : eqType) (r1 r2 : result T) :=
  (r1 == NotYet) || (r1 == r2).

Lemma eval_com_leq cast s c k k' :
  k <= k' ->
  refine_result (eval_com cast c s k) (eval_com cast c s k').
Proof.
move=> Pk; elim: k' k Pk s c => [|k' IH] [|k] // /IH {IH} IH s.
rewrite /refine_result.
case=> [x e|x e|e e'|x e|e| |c1 c2|e ct ce|e c] /=; try by rewrite eqxx ?orbT.
- case/orP: (IH s c1) => [/eqP -> //|/eqP ->].
  case: (eval_com _ c1 _ _) => [s'| |] //=.
  by eauto.
- by case: eval_expr=> //= b; eauto.
by case: eval_expr=> //= b; eauto.
Qed.

End Monotonicity.

(** Free variables that occur in a command or expression. *)

Fixpoint vars_e e :=
  match e with
  | Var x => fset1 x
  | Bool _ => fset0
  | Num _ => fset0
  | Binop _ e1 e2 => vars_e e1 `|` vars_e e2
  | ENil => fset0
  | Neg e => vars_e e
  | Offset e => vars_e e
  | Size e => vars_e e
  | Cast e => vars_e e
  end.

Fixpoint vars_c c :=
  match c with
  | Assn x e => x |` vars_e e
  | Load x e => x |` vars_e e
  | Store e e' => vars_e e `|` vars_e e'
  | Alloc x e => x |` vars_e e
  | Free e => vars_e e
  | Skip => fset0
  | Seq c1 c2 => vars_c c1 `|` vars_c c2
  | If e ct ce => vars_e e `|` vars_c ct `|` vars_c ce
  | While e c => vars_e e `|` vars_c c
  end.

(** Potentially modified variables in a command. *)

Fixpoint mod_vars_c c :=
  match c with
  | Assn x _   => fset1 x
  | Load x _   => fset1 x
  | Store _ _  => fset0
  | Alloc x _  => fset1 x
  | Free _     => fset0
  | Skip       => fset0
  | Seq c1 c2  => mod_vars_c c1 `|` mod_vars_c c2
  | If _ c1 c2 => mod_vars_c c1 `|` mod_vars_c c2
  | While _ c  => mod_vars_c c
  end.

Lemma mod_vars_cP cast s s' c x k :
  eval_com cast c s k = Done s' ->
  x \notin mod_vars_c c ->
  s'.1 x = s.1 x.
Proof.
elim: k s s' c=> [|k IH] //= [ls h] s'.
case=> [x' e|x' e|e e'|x' e|e| |c1 c2|e c1 c2|e c] /=; rewrite 1?in_fset1.
- by move=> [<-] {s'}; rewrite setmE => /negbTE ->.
- case: eval_expr=> // p sz.
  case: getm=> //= v [<-] {s'}.
  by rewrite setmE => /negbTE ->.
- case: eval_expr=> // p sz.
  by case: updm=> //= h' [<-] {s'} _.
- case: eval_expr=> [| [n|] | |] //= [<-] {s'}.
  by rewrite setmE => /negbTE ->.
- case: eval_expr=> // p sz.
  by case: ifP=> // Hp; case: ifP=> //= Hp' [<-].
- by move=> [<-].
- case e1: eval_com => [s''| |] //= e2.
  rewrite in_fsetU=> /norP [nc1 nc2].
  by rewrite (IH _ _ _ e2) // (IH _ _ _ e1).
- rewrite in_fsetU.
  by case: eval_expr => [[] | | | ] //= he /norP [nc1 nc2];
  rewrite (IH _ _ _ he).
- by case: eval_expr=> [[] | | | ] //= he hx;
  rewrite (IH _ _ _ he) //= fsetUid.
Qed.

Lemma mod_vars_c_subset c : fsubset (mod_vars_c c) (vars_c c).
Proof.
elim: c=> [x e|x e|e e'|x e|e| |c1 IH1 c2 IH2|e c1 IH1 c2 IH2|e c IH] /=;
rewrite ?fsub0set ?fsub1set ?in_fset1U ?eqxx //.
- by rewrite fsetUSS.
- by rewrite -fsetUA; apply: fsubsetU; rewrite fsetUSS // orbT.
by rewrite fsubsetU // IH orbT.
Qed.

(** Basic lemmas about the semantics *)

Lemma eval_expr_unionm cast ls1 ls2 e :
  fsubset (vars_e e) (domm ls1) ->
  eval_expr cast e (unionm ls1 ls2) =
  eval_expr cast e ls1.
Proof.
elim: e => [x|b|n|b e1 IH1 e2 IH2|e IH| |e IH|e IH|e IH] //=.
- by rewrite fsub1set unionmE => /dommP [v ->].
- by rewrite fsubUset=> /andP [/IH1 {IH1} -> /IH2 {IH2} ->].
- by case: cast IH=> // IH sub; rewrite IH.
- by case: cast IH=> // IH sub; rewrite IH.
- by case: cast IH=> // IH sub; rewrite IH.
by case: cast IH=> // IH sub; rewrite IH.
Qed.

Lemma eval_binop_names b v1 v2 :
  fsubset (names (eval_binop b v1 v2)) (names (v1, v2)).
Proof.
by case: b v1 v2=> [] [b1|n1|p1 sz1|] [b2|n2|p2 sz2|];
rewrite namespE /= !namesvE ?fsub0set ?fsubsetUl ?fsubsetUr.
Qed.

Lemma eval_expr_names cast ls e :
  fsubset (names (eval_expr cast e ls)) (names ls).
Proof.
elim: e=> [x|b|n|b e1 IH1 e2 IH2|e IH| |e IH|e IH|e IH] /=;
  try by rewrite namesvE fsub0set.
- case get_x: (ls x) => [v|] /=; last by rewrite namesvE fsub0set.
  apply/fsubsetP=> i i_v; apply/namesmP; exists x; first by rewrite mem_domm get_x.
  by rewrite get_x in_fsetU [names (Some v)]/= i_v orbT.
- rewrite (fsubset_trans (eval_binop_names b _ _)) // namespE /=.
  by rewrite fsubUset IH1 IH2.
- by case: eval_expr => *; rewrite namesvE fsub0set.
- by case: eval_expr => *; rewrite namesvE fsub0set.
- by case: eval_expr => *; rewrite namesvE fsub0set.
case: cast IH=> //.
by case: (eval_expr _ _ _)=> *; rewrite namesvE fsub0set.
Qed.

(* Not provided by rocq-nom. *)
Lemma namesmE (T S : decNominalOrdType) (m : {fmap T -> S}) :
  names m = names (domm m) `|` names (codomm m).
Proof.
apply/eq_fset=> n; apply/namesmP/fsetUP.
- case=> x x_dom; case/dommP: (x_dom) => y mx.
  rewrite mx in_fsetU => /orP [nx|ny]; [left|right]; apply/namesfsP.
    by exists x.
  by exists y => //; apply/codommP; exists x.
case=> [/namesfsP [x x_dom nx]|/namesfsP [y /codommP [x mx] ny]].
  by exists x; rewrite // in_fsetU nx.
by exists x; [apply/dommP; exists y|rewrite mx in_fsetU ny orbT].
Qed.

Lemma domm_mkblock i vs :
  domm (mkblock i vs) = fset [seq (i, Posz n) | n <- iota 0 (size vs)].
Proof.
apply/eqP; rewrite eqEfsubset; apply/andP; split; apply/fsubsetP => /= - [i' n].
  move=> /dommP [v].
  rewrite mkblockE /= in_fset.
  have [-> {i'}|] //= := altP eqP.
  case: n=> [n|] //=.
  case: ifP=> [n_vs|] //= [e].
  apply/mapP; exists n=> //.
  by rewrite mem_iota.
rewrite in_fset=> /mapP /= [n'].
rewrite mem_iota /= add0n => n_vs [-> ->].
apply/dommP; exists (nth VNil vs n').
by rewrite mkblockE /= eqxx n_vs.
Qed.

Lemma names_domm_mkblock i vs :
  names (domm (mkblock i vs)) = if nilp vs then fset0 else fset1 i.
Proof.
case: ifP=> [/nilP ->|nnil_vs].
  rewrite (_ : mkblock i [::] = emptym) ?domm0 ?namesfs0 //.
  apply/eq_fmap=> p; rewrite mkblockE /= emptymE.
  by case: ifP=> //; case: p.2.
rewrite domm_mkblock names_fset.
apply/eqP; rewrite eqEfsubset; apply/andP; split; apply/fsubsetP=> i'.
  case/namessP=> /= [[i'' n] /mapP [n' ?] [-> ?]].
  by rewrite in_fsetU /= namesT in_fset0 orbF namesnE.
move=> /fset1P ->.
apply/namessP; exists (i, Posz 0).
  apply/mapP; exists 0=> //.
  rewrite mem_iota /= add0n.
  by case: vs nnil_vs.
by rewrite in_fsetU /= namesT in_fset0 orbF namesnE in_fset1 eqxx.
Qed.

Lemma codomm_mkblock i vs : codomm (mkblock i vs) = fset vs.
Proof.
apply/eqP; rewrite eqEfsubset; apply/andP; split; apply/fsubsetP=> v.
  case/codommP=> /= - [i' n].
  rewrite mkblockE /=.
  have [_ {i'}|] //= := altP eqP.
  case: n=> [n|] //=.
  case: ifP=> [n_vs|] //= [<-].
  rewrite in_fset.
  by apply/mem_nth.
rewrite in_fset => v_vs.
apply/codommP.
exists (i, Posz (index v vs)).
by rewrite mkblockE /= eqxx index_mem v_vs nth_index.
Qed.

Lemma names_codomm_mkblock i vs :
  names (codomm (mkblock i vs)) = names vs.
Proof. by rewrite codomm_mkblock names_fset. Qed.

Lemma names_mkblock i vs :
  names (mkblock i vs) = if nilp vs then fset0 else i |` names vs.
Proof.
rewrite namesmE names_domm_mkblock names_codomm_mkblock.
case: vs=> //=.
by rewrite fset0U namessE.
Qed.

Lemma names_mkblock_fsubset i vs :
  fsubset (names (mkblock i vs)) (i |` names vs).
Proof.
by rewrite names_mkblock fun_if if_arg fsub0set fsubset_refl if_same.
Qed.

Lemma fdisjoint_names_domm h1 h2 :
  fdisjoint (names (domm h1)) (names (domm h2)) ->
  fdisjoint (domm h1) (domm h2).
Proof.
move=> /fdisjointP dis; apply/fdisjointP=> p Pp.
have /dis Pi: p.1 \in names (domm h1).
  by apply/namesfsP; exists p=> //=; apply/fsetUP; left; apply/namesnP.
apply: contra Pi=> Pi; apply/namesfsP; exists p=> //.
by apply/fsetUP; left; apply/namesnP.
Qed.

Definition stateu s1 s2 : locals * heap :=
  (unionm s1.1 s2.1, unionm s1.2 s2.2).

Lemma eval_com_vars safe s s' c k :
  fsubset (vars_c c) (domm s.1) ->
  eval_com safe c s k = Done s' ->
  domm s'.1 = domm s.1.
Proof.
elim: k s s' c => [|k IH] /= s s'; first by [].
case=> [x e|x e|e e'|x e|e| |c1 c2|e c1 c2|e c] /=;
rewrite ?fsubU1set ?fsubUset.
- case/andP=> [Px Pe] [<-]; rewrite domm_set /=.
  apply/eqP; rewrite eqEfsubset; apply/andP; split.
    by rewrite fsubU1set Px fsubset_refl.
  by rewrite fsubsetUr.
- case/andP=> [Px Pe].
  case: eval_expr => // p sz; case: getm=> [v|] //= [<-] {s'}.
  rewrite domm_set.
  apply/eqP; rewrite eqEfsubset; apply/andP; split.
    by rewrite fsubU1set Px fsubset_refl.
  by rewrite fsubsetUr.
- case/andP=> Pe Pe'.
  by case: eval_expr => // p sz; rewrite /updm; case: getm=> [v|] //= [<-] {s'}.
- case: eval_expr => [|[n|]| |] // /andP [Px Pe] [<-] /=.
  rewrite domm_set.
  apply/eqP; rewrite eqEfsubset; apply/andP; split; last exact: fsubsetUr.
  by rewrite fsubUset fsubset_refl andbT fsub1set.
- case: eval_expr => // p sz.
  by have [|]:= altP eqP=> // _; case: ifP=> //= in_h1 sub [<-] {s'}.
- by move=> _ [<-] {s'}.
- case/andP=> vars_c1 vars_c2.
  case ev_c1: (eval_com _ _ _) => [s''| |] //= ev_c2.
  move: vars_c2; rewrite -(IH _ _ _ vars_c1 ev_c1) => vars_c2.
  by rewrite -(IH _ _ _ vars_c2 ev_c2).
- case: eval_expr=> // - b.
  by rewrite -andbA => /and3P [_ vars_c1 vars_c2]; case: b; eapply IH; eauto.
case: eval_expr=> // - [] P; apply: IH; try by rewrite fsub0set.
by rewrite /= fsetUC -fsetUA fsetUid fsubUset.
Qed.

End Basic.

Arguments Error {_}.
Arguments NotYet {_}.

Infix "∪" := stateu (at level 40, left associativity) : state_scope.

Global Instance stateu_eqvar : Equivariant stateu.
Proof. solve_equivariant. Qed.
