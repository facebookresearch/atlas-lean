/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.InteractiveProofs.TQBFPolyTimeParse

/-!
# The verifier's run mod `p` in unary

The decision of Shamir's verifier for TQBF, `runNat`, computed on unary numbers:

* `upoly_hornerNat`, `upoly_reduceU`, `upoly_cnfNat`: Horner evaluation, one operator step and
  the arithmetized CNF formula mod `p`, with the formula's variables capped at the number of
  coordinates (`getD_map_length_min`).
* `opCode m o`: the operator `o` as two flags and its variable capped at `m`, in unary;
  `isPolyTime_shamirOpsCode`: Shamir's operator sequence in this form, by a left fold over the
  prefix (`opsStep_foldl`).
* `runStep`: one round of the run on unary data; `runFinal_foldl_runStep`: folding it over the
  zipped operators, challenges and reply residues gives `runNat`.
* `wellFormedB_eq`: the well-formedness test by capped variables and counts.
-/

@[expose] public section

namespace Cslib.Complexity.TQBFProtocol

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory Cslib.Complexity.QBFArithmetization Cslib.Logic.LegacyPL

/-! ### Arithmetic mod `p` -/

theorem hornerNat_eq_foldr (p : ℕ) (cs : List ℕ) (t : ℕ) :
    hornerNat p cs t = cs.foldr (fun c h => (c + t * h) % p) 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [hornerNat, ih, List.foldr_cons]

theorem hornerNat_map_mod (p : ℕ) (cs : List ℕ) (t : ℕ) :
    hornerNat p (cs.map (· % p)) t = hornerNat p cs t := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, hornerNat, ih, Nat.mod_add_mod]

/-- **One operator step mod `p` from flags.** For $p > 0$ and the flags `lin`, `ex` of an operator:
`lin` gives $(c a_1 + (1 - c) a_0) \bmod p$, otherwise `ex` gives $1 - (1 - a_1)(1 - a_0)$ and the
remaining case $a_1 a_0$, all mod $p$ as in `reduceNat`. -/
def reduceU (p : ℕ) (lin ex : Bool) (c a₁ a₀ : ℕ) : ℕ :=
  if lin then (c * a₁ + subMod p 1 c * a₀) % p
  else if ex then subMod p 1 (subMod p 1 a₁ * subMod p 1 a₀) else a₁ * a₀ % p

/-- **Flags of an operator.** `opFlags (.all v) = (false, false)`,
`opFlags (.ex v) = (false, true)` and `opFlags (.lin v) = (true, false)`. -/
def opFlags : ArithOp → Bool × Bool
  | .all _ => (false, false)
  | .ex _ => (false, true)
  | .lin _ => (true, false)

theorem reduceU_opFlags (p : ℕ) (o : ArithOp) (c a₁ a₀ : ℕ) :
    reduceU p (opFlags o).1 (opFlags o).2 c a₁ a₀ = reduceNat p o c a₁ a₀ := by
  cases o <;> rfl

/-- **Code of an operator.** The flags of `o` and its variable capped at `m`, in unary:
`((opFlags o).1, (opFlags o).2, List.replicate (min o.var m) ())`. -/
def opCode (m : ℕ) (o : ArithOp) : Bool × Bool × List Unit :=
  ((opFlags o).1, (opFlags o).2, List.replicate (min o.var m) ())

private theorem getD_min {β : Type} (xs : List β) (v : ℕ) (d : β) :
    xs.getD (min v xs.length) d = xs.getD v d := by
  by_cases h : v < xs.length
  · rw [Nat.min_eq_left h.le]
  · rw [Nat.min_eq_right (by omega), List.getD_eq_default _ _ le_rfl,
      List.getD_eq_default _ _ (by omega)]

private theorem set_min {β : Type} (xs : List β) (v : ℕ) (r : β) :
    xs.set (min v xs.length) r = xs.set v r := by
  by_cases h : v < xs.length
  · rw [Nat.min_eq_left h.le]
  · rw [Nat.min_eq_right (by omega), List.set_eq_of_length_le le_rfl,
      List.set_eq_of_length_le (by omega)]

theorem length_getD_map_replicate (xs : List ℕ) (n : ℕ) :
    ((xs.map fun r => List.replicate r ()).getD n []).length = xs.getD n 0 := by
  rw [show ([] : List Unit) = List.replicate 0 () from rfl, List.getD_map, List.length_replicate]

theorem getD_map_length_min (xs : List (List Unit)) (v : ℕ) :
    (xs.map List.length).getD v 0 = (xs.getD (min v xs.length) []).length := by
  rw [getD_min, show (0 : ℕ) = ([] : List Unit).length from rfl, List.getD_map]

theorem cnfNat_eq_foldr (p : ℕ) (φ : CNF) (xs : List ℕ) :
    cnfNat p φ xs = φ.foldr (fun C acc => clauseNat p C xs * acc % p) (1 % p) := by
  induction φ with
  | nil => rfl
  | cons C φ ih => rw [cnfNat, ih, List.foldr_cons]

theorem clauseProdNat_eq_foldr (p : ℕ) (C : CNFClause) (xs : List ℕ) :
    clauseProdNat p C xs = C.foldr (fun l acc => subMod p 1 (litNat p l xs) * acc % p) (1 % p) := by
  induction C with
  | nil => rfl
  | cons l C ih => rw [clauseProdNat, ih, List.foldr_cons]

section unary

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]

theorem upoly_subMod {p a b : α → ℕ} (hp : UPoly p) (ha : UPoly a) (hb : UPoly b) :
    UPoly fun x => subMod (p x) (a x) (b x) :=
  (ha.add (hp.sub (hb.mod hp))).mod hp

theorem upoly_hornerNat {p t : α → ℕ} {cs : α → List (List Unit)} (hp : UPoly p)
    (hpos : ∀ a, 0 < p a) (ht : UPoly t) (hcs : IsPolyTime cs) :
    UPoly fun a => hornerNat (p a) ((cs a).map List.length) (t a) := by
  have hf : UPoly fun q : α × List Unit × List Unit =>
      (q.2.2.length + t q.1 * q.2.1.length) % p q.1 :=
    ((upoly_of_unit (isPolyTime_prod_snd.comp isPolyTime_prod_snd)).add ((UPoly.comp
      isPolyTime_prod_fst ht).mul
      (upoly_of_unit (isPolyTime_prod_snd.comp isPolyTime_prod_fst)))).mod (UPoly.comp
        isPolyTime_prod_fst hp)
  refine (upoly_foldr (f := fun a (c : List Unit) h => (c.length + t a * h) % p a)
    (init := fun _ => 0) (b := p) hcs hf (upoly_const 0) hp (fun a => Nat.zero_le _)
    (fun a x n => (Nat.mod_lt _ (hpos a)).le)).congr (fun a => ?_)
  rw [hornerNat_eq_foldr, List.foldr_map]

theorem upoly_reduceU {p c a₁ a₀ : α → ℕ} {lin ex : α → Bool} (hp : UPoly p)
    (hlin : IsPolyTime lin) (hex : IsPolyTime ex) (hc : UPoly c) (h₁ : UPoly a₁)
    (h₀ : UPoly a₀) : UPoly fun x => reduceU (p x) (lin x) (ex x) (c x) (a₁ x) (a₀ x) :=
  (UPoly.ite hlin (((hc.mul h₁).add ((upoly_subMod hp (upoly_const 1) hc).mul h₀)).mod hp)
    (UPoly.ite hex (upoly_subMod hp (upoly_const 1) ((upoly_subMod hp (upoly_const 1) h₁).mul
      (upoly_subMod hp (upoly_const 1) h₀))) ((h₁.mul h₀).mod hp))).congr (fun _ => rfl)

theorem upoly_litNat {p : α → ℕ} {xs : α → List (List Unit)} {l : α → ℕ × Bool} (hp : UPoly p)
    (hxs : IsPolyTime xs) (hl : IsPolyTime l) :
    UPoly fun a => litNat (p a) (l a) ((xs a).map List.length) := by
  have hv : UPoly fun a => ((xs a).getD (min (l a).1 (xs a).length) []).length :=
    upoly_of_unit (isPolyTime_getD hxs (upoly_min_nat (hl.comp isPolyTime_prod_fst) (upoly_length
      hxs))
      (isPolyTime_fun_const [])) |>.congr (fun a => by simp)
  refine (UPoly.ite (hl.comp isPolyTime_prod_snd) (hv.mod hp) (upoly_subMod hp (upoly_const 1)
    hv)).congr
    (fun a => ?_)
  rcases hla : l a with ⟨v, b⟩
  cases b <;> simp only [litNat, hla, getD_map_length_min, ↓reduceIte, Bool.false_eq_true,
    Function.comp_apply]

theorem upoly_clauseNat {p : α → ℕ} {xs : α → List (List Unit)} {C : α → CNFClause}
    (hp : UPoly p) (hpos : ∀ a, 0 < p a) (hxs : IsPolyTime xs) (hC : IsPolyTime C) :
    UPoly fun a => clauseNat (p a) (C a) ((xs a).map List.length) := by
  have hf : UPoly fun q : α × List Unit × (ℕ × Bool) =>
      subMod (p q.1) 1 (litNat (p q.1) q.2.2 ((xs q.1).map List.length)) * q.2.1.length % p q.1 :=
    (((upoly_subMod (UPoly.comp isPolyTime_prod_fst hp) (upoly_const 1)
      (upoly_litNat (UPoly.comp isPolyTime_prod_fst hp) (isPolyTime_prod_fst.comp hxs)
        (isPolyTime_prod_snd.comp isPolyTime_prod_snd)))).mul
      (upoly_of_unit (isPolyTime_prod_snd.comp isPolyTime_prod_fst))).mod (UPoly.comp
        isPolyTime_prod_fst hp)
  have hprod := upoly_foldr (f := fun a (l : ℕ × Bool) acc =>
      subMod (p a) 1 (litNat (p a) l ((xs a).map List.length)) * acc % p a)
    (init := fun a => 1 % p a) (b := p) hC hf ((upoly_const 1).mod hp) hp
    (fun a => (Nat.mod_lt _ (hpos a)).le) (fun a x n => (Nat.mod_lt _ (hpos a)).le)
  exact (upoly_subMod hp (upoly_const 1) hprod).congr (fun a => by
    rw [clauseNat, clauseProdNat_eq_foldr])

theorem upoly_cnfNat {p : α → ℕ} {xs : α → List (List Unit)} {φ : α → CNF}
    (hp : UPoly p) (hpos : ∀ a, 0 < p a) (hxs : IsPolyTime xs) (hφ : IsPolyTime φ) :
    UPoly fun a => cnfNat (p a) (φ a) ((xs a).map List.length) := by
  have hf : UPoly fun q : α × List Unit × CNFClause =>
      clauseNat (p q.1) q.2.2 ((xs q.1).map List.length) * q.2.1.length % p q.1 :=
    ((upoly_clauseNat (UPoly.comp isPolyTime_prod_fst hp) (fun q => hpos q.1)
      (isPolyTime_prod_fst.comp hxs) (isPolyTime_prod_snd.comp isPolyTime_prod_snd)).mul
      (upoly_of_unit (isPolyTime_prod_snd.comp isPolyTime_prod_fst))).mod (UPoly.comp
        isPolyTime_prod_fst hp)
  exact (upoly_foldr (f := fun a (C : CNFClause) acc =>
      clauseNat (p a) C ((xs a).map List.length) * acc % p a)
    (init := fun a => 1 % p a) (b := p) hφ hf ((upoly_const 1).mod hp) hp
    (fun a => (Nat.mod_lt _ (hpos a)).le) (fun a x n => (Nat.mod_lt _ (hpos a)).le)).congr
    (fun a => (cnfNat_eq_foldr _ _ _).symm)

end unary

/-! ### Shamir's operator sequence in unary -/

/-- **One step of building Shamir's operators.** For a quantifier $(e, v)$, with $v$ capped at
$m$ in unary as $v'$: append $v'$ to the outer variables $w$ and append to the operators the
quantifier code `(false, e, v')` followed by the linearization codes `(true, false, u)` of
$w \mathbin{+\!\!+} [v']$. -/
private def opsStep (m : ℕ) (st : List (List Unit) × List (Bool × Bool × List Unit))
    (q : Bool × ℕ) :
    List (List Unit) × List (Bool × Bool × List Unit) :=
  (st.1 ++ [List.replicate (min q.2 m) ()], st.2 ++ ((false, q.1, List.replicate (min q.2 m) ()) ::
    (st.1 ++ [List.replicate (min q.2 m) ()]).map fun u => (true, false, u)))

private theorem opsStep_foldl (m : ℕ) : ∀ (Q : List (Bool × ℕ)) (outer : List ℕ)
    (acc : List (Bool × Bool × List Unit)),
    Q.foldl (opsStep m) (outer.map (fun v => List.replicate (min v m) ()), acc) =
      ((outer ++ Q.map Prod.snd).map (fun v => List.replicate (min v m) ()),
        acc ++ (shamirOpsFrom outer Q).map (opCode m))
  | [], outer, acc => by simp [shamirOpsFrom_nil]
  | (e, v) :: rest, outer, acc => by
    rw [List.foldl_cons]
    have h : opsStep m (outer.map (fun v => List.replicate (min v m) ()), acc) (e, v) =
        ((outer ++ [v]).map (fun v => List.replicate (min v m) ()),
          acc ++ (shamirOpsFrom outer [(e, v)]).map (opCode m)) := by
      cases e <;>
        simp [opsStep, shamirOpsFrom_cons, shamirOpsFrom_nil, linBlock, opCode, opFlags,
          ArithOp.ofQuantifier, ArithOp.var, Function.comp_def]
    rw [h, opsStep_foldl m rest (outer ++ [v])]
    simp [shamirOpsFrom_cons, shamirOpsFrom_nil, List.append_assoc]

theorem length_shamirOpsFrom_nil_le (Q : List (Bool × ℕ)) :
    (shamirOpsFrom [] Q).length ≤ Q.length * (Q.length + 3) := by
  have h := two_mul_length_shamirOpsFrom Q []
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at h
  omega

theorem length_encode_opCode (m : ℕ) (o : ArithOp) :
    (bitEncode (opCode m o)).length ≤ m + 6 := by
  simp only [opCode, encode_prod, encode_bool, List.length_append, length_delimit,
    List.length_singleton, length_encode_unit_list, List.length_replicate]
  have := Nat.min_le_right o.var m
  omega

section ops

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]

/-- **Shamir's operators in unary are polynomial-time.** If the prefix `Q` is polynomial-time
and the cap `m` is `UPoly`, then `a ↦ (shamirOps (Q a)).map (opCode (m a))`, the operators of
Shamir's sequence as flags and variables capped at `m` in unary, is polynomial-time. -/
theorem isPolyTime_shamirOpsCode {Q : α → List (Bool × ℕ)} {m : α → ℕ} (hQ : IsPolyTime Q)
    (hm : UPoly m) : IsPolyTime fun a => (shamirOps (Q a)).map (opCode (m a)) := by
  obtain ⟨qQ, hqQ⟩ := PolyDecode.length_bound hQ
  obtain ⟨qm, hqm⟩ := hm.length_bound
  have hs : IsPolyTime fun q : α × (List (List Unit) × List (Bool × Bool × List Unit)) ×
      (Bool × ℕ) => opsStep (m q.1) q.2.1 q.2.2 := by
    have h21 : IsPolyTime fun q : α × (List (List Unit) × List (Bool × Bool × List Unit)) ×
        (Bool × ℕ) => q.2.1 := isPolyTime_prod_snd.comp isPolyTime_prod_fst
    have h22 : IsPolyTime fun q : α × (List (List Unit) × List (Bool × Bool × List Unit)) ×
        (Bool × ℕ) => q.2.2 := isPolyTime_prod_snd.comp isPolyTime_prod_snd
    have hv : UPoly fun q : α × (List (List Unit) × List (Bool × Bool × List Unit)) ×
        (Bool × ℕ) => min q.2.2.2 (m q.1) :=
      upoly_min_nat (h22.comp isPolyTime_prod_snd) (UPoly.comp isPolyTime_prod_fst hm)
    have hout := (isPolyTime_fun_pair (h21.comp isPolyTime_prod_fst) hv).comp isPolyTime_list_concat
    have hlin := isPolyTime_map (g := fun _ (u : List Unit) => ((true, false, u) :
      Bool × Bool × List Unit)) hout (isPolyTime_fun_pair (isPolyTime_fun_const true)
        (isPolyTime_fun_pair (isPolyTime_fun_const false) isPolyTime_prod_snd))
    have hnew := (isPolyTime_fun_pair (isPolyTime_fun_pair (isPolyTime_fun_const false)
      (isPolyTime_fun_pair (h22.comp isPolyTime_prod_fst) hv)) hlin).comp isPolyTime_list_cons
    exact isPolyTime_fun_pair hout ((isPolyTime_fun_pair (h21.comp isPolyTime_prod_snd) hnew).comp
      isPolyTime_list_append)
  have hf := isPolyTime_foldl (init := fun _ => (([], []) :
      List (List Unit) × List (Bool × Bool × List Unit)))
    (step := fun a st q => opsStep (m a) st q) hQ (isPolyTime_fun_const ([], [])) hs
    (Polynomial.C 2 * (qQ * (Polynomial.C 2 * qm + Polynomial.C 1)) +
      qQ * (qQ + Polynomial.C 3) * (Polynomial.C 2 * qm + Polynomial.C 13) + Polynomial.C 1)
    (fun a k => by
      have h0 := opsStep_foldl (m a) ((Q a).take k) [] []
      simp only [List.map_nil, List.nil_append] at h0
      rw [h0]
      have hk : ((Q a).take k).length ≤ qQ.eval (bitEncode a).length :=
        (List.length_take_le' _ _).trans ((length_le_encode_list _).trans (hqQ a))
      have h1 := length_encode_list_le ((((Q a).take k).map Prod.snd).map
        fun v => List.replicate (min v (m a)) ()) (m a) (by
          intro y hy
          obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy
          rw [length_encode_unit_list, List.length_replicate]
          exact Nat.min_le_right _ _)
      have h2 := length_encode_list_le ((shamirOpsFrom [] ((Q a).take k)).map (opCode (m a)))
        (m a + 6) (by
          intro y hy
          obtain ⟨o, -, rfl⟩ := List.mem_map.1 hy
          exact length_encode_opCode _ _)
      have h3 := length_shamirOpsFrom_nil_le ((Q a).take k)
      simp only [List.length_map] at h1 h2
      have e1 := Nat.mul_le_mul_right (2 * m a + 1) hk
      have e2 := Nat.mul_le_mul h3 (show 2 * (m a + 6) + 1 ≤ 2 * qm.eval (bitEncode a).length + 13
        by have := hqm a; omega)
      have e3 := Nat.mul_le_mul_right (2 * qm.eval (bitEncode a).length + 13)
        (Nat.mul_le_mul hk (Nat.add_le_add_right hk 3))
      have e4 := Nat.mul_le_mul_left (qQ.eval (bitEncode a).length)
        (show 2 * m a + 1 ≤ 2 * qm.eval (bitEncode a).length + 1 by have := hqm a; omega)
      simp only [encode_prod, List.length_append, length_delimit, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C]
      omega)
  refine isPolyTime_congr (hf.comp isPolyTime_prod_snd) (fun a => ?_)
  have h0 := opsStep_foldl (m a) (Q a) [] []
  simp only [List.map_nil, List.nil_append] at h0
  simp only [Function.comp_apply]
  rw [h0]
  rfl

end ops

/-! ### One round of the run -/

/-- **One round of the run on unary data.** For the coordinates `xs`, the claim `c` and the flag
`ok`, an operator code with variable `v`, a challenge `r` and reply residues `g`: set coordinate
$v$ to $r$, make the value of $g$ at $r$ the new claim, and keep `ok` if
$c \equiv \mathrm{reduceU}(x_v, g(1), g(0)) \pmod p$, all values in unary. -/
def runStep (p : ℕ) (st : List (List Unit) × List Unit × Bool)
    (x : (Bool × Bool × List Unit) × List Unit × List (List Unit)) :
    List (List Unit) × List Unit × Bool :=
  (st.1.set x.1.2.2.length x.2.1,
    List.replicate (hornerNat p (x.2.2.map List.length) x.2.1.length) (),
    st.2.2 && decide (st.2.1.length % p = reduceU p x.1.1 x.1.2.1
      (st.1.getD x.1.2.2.length []).length (hornerNat p (x.2.2.map List.length) 1)
      (hornerNat p (x.2.2.map List.length) 0) % p))

/-- **The final test of the run.** `ok` and $c \equiv \mathrm{cnfNat}(\varphi, x) \pmod p$. -/
def runFinal (p : ℕ) (φ : CNF) (st : List (List Unit) × List Unit × Bool) : Bool :=
  st.2.2 && decide (st.2.1.length % p = cnfNat p φ (st.1.map List.length) % p)

theorem runStep_rep (p : ℕ) (xs : List ℕ) (c : ℕ) (ok : Bool) (o : ArithOp) (r : ℕ)
    (g : List ℕ) :
    runStep p (xs.map (fun r => List.replicate r ()), List.replicate c (), ok)
      (opCode xs.length o, List.replicate r (), (g.map (· % p)).map fun r => List.replicate r ()) =
    ((xs.set o.var r).map (fun r => List.replicate r ()), List.replicate (hornerNat p g r) (),
      ok && decide (c % p = reduceNat p o (xs.getD o.var 0) (hornerNat p g 1)
        (hornerNat p g 0) % p)) := by
  have hg : ((g.map (· % p)).map fun r => List.replicate r ()).map List.length = g.map (· % p) := by
    simp [List.map_map, Function.comp_def]
  simp only [runStep, opCode, List.length_replicate, hg, hornerNat_map_mod]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp only
    rw [← List.map_set, show min o.var xs.length = min o.var xs.length from rfl, set_min]
  · simp only
    rw [length_getD_map_replicate, getD_min, reduceU_opFlags]

theorem runFinal_foldl_runStep (p : ℕ) (φ : CNF) : ∀ (ops : List ArithOp) (xs : List ℕ)
    (c : ℕ) (ok : Bool) (rs : List ℕ) (gs : List (List ℕ)),
    rs.length = ops.length → gs.length = ops.length →
    runFinal p φ ((List.zip (ops.map (opCode xs.length)) (List.zip
      (rs.map fun r => List.replicate r ())
      (gs.map fun g => (g.map (· % p)).map fun r => List.replicate r ()))).foldl (runStep p)
      (xs.map (fun r => List.replicate r ()), List.replicate c (), ok)) =
    (ok && runNat p φ ops xs c rs gs)
  | [], xs, c, ok, rs, gs, hr, hg => by
    rw [List.length_eq_zero_iff.1 hr, List.length_eq_zero_iff.1 hg]
    simp [runFinal, runNat, List.map_map, Function.comp_def]
  | o :: os, xs, c, ok, r :: rs, g :: gs, hr, hg => by
    simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
    rw [runStep_rep]
    have hlen : (xs.set o.var r).length = xs.length := List.length_set
    have ih := runFinal_foldl_runStep p φ os (xs.set o.var r) (hornerNat p g r)
      (ok && decide (c % p = reduceNat p o (xs.getD o.var 0) (hornerNat p g 1)
        (hornerNat p g 0) % p)) rs gs (by simpa using hr) (by simpa using hg)
    rw [hlen] at ih
    rw [ih, runNat, Bool.and_assoc]
  | _ :: _, _, _, _, [], _, hr, _ => by simp at hr
  | _ :: _, _, _, _, _ :: _, [], _, hg => by simp at hg

/-! ### Well-formedness -/

private theorem perm_range_iff (l : List ℕ) :
    l.Perm (List.range l.length) ↔ (∀ v ∈ l, v < l.length) ∧ l.Nodup := by
  constructor
  · intro h
    exact ⟨fun v hv => List.mem_range.1 (h.mem_iff.1 hv), h.nodup_iff.2 List.nodup_range⟩
  · rintro ⟨hlt, hnd⟩
    refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 (fun a => ⟨fun ha =>
      List.mem_range.2 (hlt a ha), fun ha => ?_⟩)
    have hsub : l.toFinset ⊆ Finset.range l.length := by
      intro v hv
      exact Finset.mem_range.2 (hlt v (List.mem_toFinset.1 hv))
    have hcard : (Finset.range l.length).card ≤ l.toFinset.card := by
      rw [Finset.card_range, List.toFinset_card_of_nodup hnd]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have : a ∈ l.toFinset := heq ▸ Finset.mem_range.2 (List.mem_range.1 ha)
    exact List.mem_toFinset.1 this

theorem count_eq_foldr (u : List Unit) (l : List (List Unit)) :
    l.count u = l.foldr (fun y n => n + if y.length = u.length then 1 else 0) 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.count_cons, ih, List.foldr_cons]
    congr 1
    have : (y == u) = decide (y.length = u.length) := by
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · rintro rfl; rfl
      · intro h
        rw [eq_replicate_unit y, eq_replicate_unit u, h]
    rw [this]
    split_ifs <;> simp_all

/-- **Well-formedness test.** With $m = |Q|$ and the variables of $Q$ capped at $m$ in unary
($c_i$): every $c_i$ is less than $m$, every $c_i$ occurs once among them, and every variable of
$\varphi$ is less than $m$. -/
def wellFormedB (Q : List (Bool × ℕ)) (φ : CNF) : Bool :=
  ((Q.map fun e => List.replicate (min e.2 Q.length) ()).all fun u => decide (u.length < Q.length))
    && ((Q.map fun e => List.replicate (min e.2 Q.length) ()).all fun u =>
      decide ((Q.map fun e => List.replicate (min e.2 Q.length) ()).count u ≤ 1))
    && φ.all fun C => C.all fun l => decide (min l.1 Q.length < Q.length)

theorem wellFormedB_eq (Q : List (Bool × ℕ)) (φ : CNF) : wellFormedB Q φ = wellFormed Q φ := by
  have h2 : (φ.all fun C => C.all fun l => decide (min l.1 Q.length < Q.length)) =
      decide (∀ C ∈ φ, ∀ l ∈ C, l.1 < Q.length) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, decide_eq_true_eq]
    simp only [Nat.min_def]
    constructor
    · intro h C hC l hl
      have := h C hC l hl
      split_ifs at this with h' <;> omega
    · intro h C hC l hl
      have := h C hC l hl
      split_ifs with h' <;> omega
  have hm : (Q.map Prod.snd).length = Q.length := List.length_map _
  have h1 : (((Q.map fun e => List.replicate (min e.2 Q.length) ()).all
      fun u => decide (u.length < Q.length)) &&
      ((Q.map fun e => List.replicate (min e.2 Q.length) ()).all fun u =>
        decide ((Q.map fun e => List.replicate (min e.2 Q.length) ()).count u ≤ 1))) =
      decide ((Q.map Prod.snd).Perm (List.range Q.length)) := by
    rw [← hm, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, perm_range_iff, hm]
    simp only [List.all_eq_true, decide_eq_true_eq]
    by_cases hall : ∀ v ∈ Q.map Prod.snd, v < Q.length
    · have hcs : (Q.map fun e => List.replicate (min e.2 Q.length) ()) =
          (Q.map Prod.snd).map fun v => List.replicate v () := by
        rw [List.map_map]
        refine List.map_congr_left (fun e he => ?_)
        rw [Nat.min_eq_left (hall _ (List.mem_map_of_mem he)).le]
        rfl
      have hnd : (Q.map Prod.snd).Nodup ↔
          ((Q.map Prod.snd).map fun v => List.replicate v ()).Nodup :=
        (List.nodup_map_iff (List.replicate_left_injective ())).symm
      rw [hcs, hnd, List.nodup_iff_count_le_one]
      constructor
      · rintro ⟨-, h⟩
        refine ⟨hall, fun u => ?_⟩
        by_cases hu : u ∈ (Q.map Prod.snd).map fun v => List.replicate v ()
        · exact h u hu
        · rw [List.count_eq_zero_of_not_mem hu]
          omega
      · rintro ⟨-, h⟩
        refine ⟨fun u hu => ?_, fun u _ => h u⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
        rw [List.length_replicate]
        exact hall v hv
    · constructor
      · rintro ⟨h, -⟩
        exact absurd (fun v hv => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
          have := h _ (List.mem_map_of_mem (f := fun e : Bool × ℕ =>
            List.replicate (min e.2 Q.length) ()) he)
          rw [List.length_replicate] at this
          omega) hall
      · rintro ⟨h, -⟩
        exact absurd h hall
  rw [wellFormedB, h1, h2, wellFormed]

end Cslib.Complexity.TQBFProtocol
