/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.DecomposableLookupTables
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.AdjoinRoot


/-!
# The multilinear equality polynomial on the Boolean hypercube

`MetaMathlibExt.ComputerScience.EqualityPoly.eqPoly` and
`MetaMathlibExt.ComputerScience.EqualityPoly.equalityPoly` give the polynomial and its
coordinate-product evaluation. `MetaMathlibExt.ComputerScience.EqualityPoly.boolVec`
embeds Boolean vectors in a field.

`MetaMathlibExt.ComputerScience.EqualityPoly.eqTableStep` and
`MetaMathlibExt.ComputerScience.EqualityPoly.eqTable` construct the ordered equality table;
`MetaMathlibExt.ComputerScience.EqualityPoly.eqTableStepCounted` and
`MetaMathlibExt.ComputerScience.EqualityPoly.eqTableCounted` count its field operations.

## Main results

`MetaMathlibExt.ComputerScience.EqualityPoly.multilinear_equality_polynomial` proves,
for a field and at least one coordinate, multilinearity, evaluation, Boolean correctness,
both multilinear-extension identities, and the table's ordered output, multiset of weights,
length, and operation bound. The proof splits Boolean vectors by their first coordinate
and tracks the counted construction with a strengthened counter invariant.

Source: Srinath Setty, "Spartan: Efficient and General-Purpose zkSNARKs without Trusted Setup",
CRYPTO (2020), IACR ePrint 2019/550, §2.2 for the multilinear extension and the equality indicator,
and §7.2 for the asymptotic table bound.

Source: Binyi Chen, Benedikt Bünz, Dan Boneh and Zhenfei Zhang, "HyperPlonk: Plonk with Linear-Time
Prover and High-Degree Custom Gates", EUROCRYPT (2023), IACR ePrint 2022/1355, §3.2 for the
coordinate product.
-/

@[expose] public section

namespace MetaMathlibExt.ComputerScience.EqualityPoly

open MetaMathlibExt.Complexity.KeyTheorems.Algebrization

/-- **Product formula for the equality polynomial.** Let `s` be a natural number and `F` a field.
The equality polynomial is `∏ i, (X (inl i) * X (inr i) + (1 - X (inl i)) * (1 - X (inr i)))`, the
polynomial `eq̃(x,y) = ∏_{i=1}^{s} (x_i y_i + (1 - x_i)(1 - y_i)) ∈ F[x_1,…,x_s,y_1,…,y_s]`.
-/
noncomputable def eqPoly {s : ℕ} {F : Type*} [Field F] : MvPolynomial (Fin s ⊕ Fin s) F :=
  ∏ i : Fin s, (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)
    + (1 - MvPolynomial.X (Sum.inl i)) * (1 - MvPolynomial.X (Sum.inr i)))

/-- **Equality polynomial (evaluation).** Let `s` be a natural number, `F` a field and
`x, y ∈ F ^ s`. The equality polynomial evaluated at `(x, y)` is
`∏ i, (x i * y i + (1 - x i) * (1 - y i))`, the evaluation of
`eq̃(x,y) = ∏_{i=1}^{s} (x_i y_i + (1 - x_i)(1 - y_i)) ∈ F[x_1,…,x_s,y_1,…,y_s]`. -/
noncomputable def equalityPoly {s : ℕ} {F : Type*} [Field F]
    (x y : Fin s → F) : F :=
  ∏ i : Fin s, (x i * y i + (1 - x i) * (1 - y i))

/-- **Boolean vectors in the field.** Embed `{0,1}^s`, represented as `Fin s → Bool`,
into `F ^ s` by sending `true` to `1` and `false` to `0`. -/
def boolVec {s : ℕ} {F : Type*} [Field F] (a : Fin s → Bool) : Fin s → F :=
  fun i => if a i then 1 else 0

/-- **One layer of the equality table.** Given the table for the first `k` coordinates
and the next coordinate `ri`, produce the table for `k + 1` coordinates by splitting
each entry `v` into `v * (1 - ri)` and `v * ri`. -/
def eqTableStep {F : Type*} [Field F] (t : List F) (ri : F) : List F :=
  t.flatMap (fun v => [v * (1 - ri), v * ri])

/-- **Building the equality table by ordered doubling.** Start with the singleton list $[1]$. For
each coordinate $r_i$ in input order, replace each current entry $v$, in order, by $v(1-r_i)$
followed by $v r_i$. -/
def eqTable {F : Type*} [Field F] (r : List F) : List F :=
  r.foldl eqTableStep [1]

/-- **One counted layer of the equality table.** Apply one layer to the table `t`,
threading an operation counter: for each entry `v`, compute `s = 1 - ri` (one
subtraction), `a = v * s` and `b = v * ri` (two multiplications), adding `1` to the
counter per operation, so `3` per entry. The list is built in the same order as
`eqTableStep` (via reverse). -/
def eqTableStepCounted {F : Type*} [Field F] (acc : List F × ℕ) (ri : F) : List F × ℕ :=
  match acc with
  | (t, c) =>
    match t.foldl (fun (p : List F × ℕ) v =>
      match p with
      | (l, cnt) =>
        let s := 1 - ri
        let cnt1 := cnt + 1
        let a := v * s
        let cnt2 := cnt1 + 1
        let b := v * ri
        let cnt3 := cnt2 + 1
        (b :: a :: l, cnt3)) ([], c) with
    | (lrev, c') => (lrev.reverse, c')

/-- **Counting field operations in the equality-table construction.** Fold `eqTableStepCounted` over
the coordinates of `r` starting from `([1], 0)`: the list is the equality table and the counter is
the number of field operations performed (one per subtraction/multiplication in the run). -/
def eqTableCounted {F : Type*} [Field F] (r : List F) : List F × ℕ :=
  r.foldl eqTableStepCounted ([1], 0)

private theorem weight {s : ℕ} {F : Type*} [Field F]
    (r : Fin s → F) (b : Fin s → Bool) :
    equalityPoly r (boolVec b) = ∏ i, if b i then r i else 1 - r i := by
  apply Finset.prod_congr rfl
  intro i hi
  cases h : b i <;> simp [boolVec, h]

private theorem evaluation {s : ℕ} {F : Type*} [Field F] (x y : Fin s → F) :
    MvPolynomial.eval (Sum.elim x y) (eqPoly (s := s) (F := F)) =
      equalityPoly x y := by
  simp [eqPoly, equalityPoly]

private theorem boolean {s : ℕ} {F : Type*} [Field F] (a b : Fin s → Bool) :
    equalityPoly (boolVec a) (boolVec b) = if a = b then (1 : F) else 0 := by
  classical
  rw [weight]
  by_cases h : a = b
  · subst b
    simp only [ite_true]
    apply Finset.prod_eq_one
    intro i hi
    cases h : a i <;> simp [boolVec, h]
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases ha : a i <;> cases hb : b i <;> simp_all [boolVec]

private theorem boolean_extension {s : ℕ} {F : Type*} [Field F]
    (f : (Fin s → Bool) → Bool) (r : Fin s → F) :
    multilinearExt f r =
      ∑ b : Fin s → Bool, equalityPoly r (boolVec b) * (if f b then (1 : F) else 0) := by
  unfold multilinearExt
  apply Finset.sum_congr rfl
  intro b hb
  rw [weight, mul_comm]

private theorem field_extension {s : ℕ} {F : Type*} [Field F]
    (f : (Fin s → Bool) → F) (r : Fin s → F) :
    Cslib.Complexity.DecomposableLookupTables.tableMultilinearExt f r =
      ∑ b : Fin s → Bool, equalityPoly r (boolVec b) * f b := by
  classical
  unfold Cslib.Complexity.DecomposableLookupTables.tableMultilinearExt
  apply Finset.sum_congr rfl
  intro b hb
  simp [multilinearExt, ← weight, mul_comm]

private theorem step_length {F : Type*} [Field F] (t : List F) (r : F) :
    (eqTableStep t r).length = 2 * t.length := by
  simp [eqTableStep, Nat.mul_comm]

private theorem counted_fold {F : Type*} [Field F] (r : F) (t l : List F) (c : ℕ) :
    t.foldl (fun (p : List F × ℕ) v =>
      (v * r :: v * (1 - r) :: p.1, p.2 + 1 + 1 + 1)) (l, c) =
      ((eqTableStep t r).reverse ++ l, c + 3 * t.length) := by
  induction t generalizing l c with
  | nil => simp [eqTableStep]
  | cons v t ih =>
    simp [List.foldl_cons, ih, eqTableStep, List.append_assoc]
    omega

private theorem counted_step {F : Type*} [Field F] (t : List F) (c : ℕ) (r : F) :
    eqTableStepCounted (t, c) r = (eqTableStep t r, c + 3 * t.length) := by
  simp [eqTableStepCounted, counted_fold]

private theorem table_fold {F : Type*} [Field F] (r t : List F) (c : ℕ) :
    (r.foldl eqTableStepCounted (t, c)).1 = r.foldl eqTableStep t ∧
    (r.foldl eqTableStepCounted (t, c)).1.length = 2 ^ r.length * t.length ∧
    (r.foldl eqTableStepCounted (t, c)).2 + 3 * t.length =
      c + 3 * (2 ^ r.length * t.length) := by
  induction r generalizing t c with
  | nil => simp
  | cons a r ih =>
    simp only [List.foldl_cons, counted_step]
    obtain ⟨h₁, h₂, h₃⟩ := ih (eqTableStep t a) (c + 3 * t.length)
    refine ⟨h₁, ?_, ?_⟩
    · simpa [step_length, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h₂
    · simp only [step_length] at h₃
      simp only [List.length_cons, pow_succ]
      nlinarith [h₃]

private theorem factor_degree {s : ℕ} {F : Type*} [Field F]
    (v : Fin s ⊕ Fin s) (i : Fin s) :
    MvPolynomial.degreeOf v
      (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) +
        (1 - MvPolynomial.X (Sum.inl i)) * (1 - MvPolynomial.X (Sum.inr i)) :
          MvPolynomial (Fin s ⊕ Fin s) F) ≤
      (if v = Sum.inl i then 1 else 0) + (if v = Sum.inr i then 1 else 0) := by
  classical
  have h (j : Fin s ⊕ Fin s) :
      MvPolynomial.degreeOf v (1 - MvPolynomial.X j : MvPolynomial (Fin s ⊕ Fin s) F) ≤
        if v = j then 1 else 0 := by
    simpa [sub_eq_add_neg, MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_X] using
      MvPolynomial.degreeOf_add_le v (1 : MvPolynomial (Fin s ⊕ Fin s) F)
        (-MvPolynomial.X j)
  apply (MvPolynomial.degreeOf_add_le v _ _).trans
  apply max_le
  · simpa [MvPolynomial.degreeOf_X] using
      MvPolynomial.degreeOf_mul_le v
        (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin s ⊕ Fin s) F)
        (MvPolynomial.X (Sum.inr i))
  · exact (MvPolynomial.degreeOf_mul_le v _ _).trans (Nat.add_le_add (h _) (h _))

private theorem multilinear {s : ℕ} {F : Type*} [Field F] (v : Fin s ⊕ Fin s) :
    MvPolynomial.degreeOf v (eqPoly (s := s) (F := F)) ≤ 1 := by
  classical
  apply (MvPolynomial.degreeOf_prod_le v Finset.univ _).trans
  apply (Finset.sum_le_sum fun i hi => factor_degree v i).trans
  cases v <;> simp

private theorem step_append {F : Type*} [Field F] (t u : List F) (r : F) :
    eqTableStep (t ++ u) r = eqTableStep t r ++ eqTableStep u r := by
  simp [eqTableStep]

private theorem step_scale {F : Type*} [Field F] (t : List F) (r c : F) :
    eqTableStep (t.map (c * ·)) r = (eqTableStep t r).map (c * ·) := by
  simp [eqTableStep, List.flatMap_map, List.map_flatMap, mul_assoc]

private theorem fold_append {F : Type*} [Field F] (r t u : List F) :
    r.foldl eqTableStep (t ++ u) = r.foldl eqTableStep t ++ r.foldl eqTableStep u := by
  induction r generalizing t u with
  | nil => rfl
  | cons a r ih => simp only [List.foldl_cons, step_append, ih]

private theorem fold_scale {F : Type*} [Field F] (r t : List F) (c : F) :
    r.foldl eqTableStep (t.map (c * ·)) = (r.foldl eqTableStep t).map (c * ·) := by
  induction r generalizing t with
  | nil => rfl
  | cons a r ih => simp only [List.foldl_cons, step_scale, ih]

private theorem table_cons {F : Type*} [Field F] (r : List F) (a : F) :
    eqTable (a :: r) = (eqTable r).map ((1 - a) * ·) ++ (eqTable r).map (a * ·) := by
  change r.foldl eqTableStep [1 * (1 - a), 1 * a] = _
  rw [show [1 * (1 - a), 1 * a] =
    [1].map ((1 - a) * ·) ++ [1].map (a * ·) by simp]
  rw [fold_append, fold_scale, fold_scale]
  rfl

private theorem table_weights_sum {s : ℕ} {F : Type*} [Field F] (r : Fin s → F) :
    (↑(eqTable (List.ofFn r)) : Multiset F) =
      ∑ b : Fin s → Bool, {equalityPoly r (boolVec b)} := by
  classical
  induction s with
  | zero => simp [eqTable, equalityPoly]
  | succ s ih =>
    rw [List.ofFn_succ, table_cons, ← Multiset.coe_add, ← Multiset.map_coe,
      ← Multiset.map_coe, ih]
    have h := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => Bool))
      (fun p : Bool × (Fin s → Bool) =>
        ({equalityPoly r (boolVec (Fin.cons p.1 p.2))} : Multiset F))
      (fun b : Fin (s + 1) → Bool => ({equalityPoly r (boolVec b)} : Multiset F))
      (fun p => rfl)
    rw [← h, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [weight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Bool.false_eq_true, ite_false, ite_true]
    simp only [← Multiset.mapAddMonoidHom_apply, map_sum]
    simp only [Multiset.mapAddMonoidHom_apply, Multiset.map_singleton]
    exact add_comm _ _

private theorem table_weights {s : ℕ} {F : Type*} [Field F] (r : Fin s → F) :
    (↑(eqTable (List.ofFn r)) : Multiset F) =
      Finset.univ.val.map (fun b : Fin s → Bool => equalityPoly r (boolVec b)) := by
  rw [table_weights_sum, Finset.sum_eq_multiset_sum]
  simpa only [Multiset.map_map, Function.comp_apply] using
    Multiset.sum_map_singleton
      (Finset.univ.val.map (fun b : Fin s → Bool => equalityPoly r (boolVec b)))

/-- **Properties of the multilinear equality polynomial.** Let $s \ge 1$ and let $F$ be a field. The
equality polynomial $\widetilde{\mathrm{eq}}(x,y)=\prod_{i=1}^{s}(x_iy_i+(1-x_i)(1-y_i))$ in
$F[x_1,\dots,x_s,y_1,\dots,y_s]$ (`eqPoly`) has the following properties.

- It has degree at most $1$ in every variable.
- Its evaluation at $(x,y) \in F^s \times F^s$ is $\prod_{i=1}^{s}(x_iy_i+(1-x_i)(1-y_i))$
  (`equalityPoly x y`).
- For $a,b \in \{0,1\}^s$, embedded in $F^s$ by `boolVec`, its value is $1$ if $a=b$ and $0$
  otherwise.
- For every $f:\{0,1\}^s\to\{0,1\}$ and $r \in F^s$, the Boolean multilinear extension
  `multilinearExt f r` equals $\sum_{b\in\{0,1\}^s}\widetilde{\mathrm{eq}}(r,b)\,f(b)$, with $f(b)$
  read as $0$ or $1$ in $F$.
- For every $f:\{0,1\}^s\to F$ and $r \in F^s$, the field-valued multilinear extension
  `tableMultilinearExt f r` equals $\sum_{b\in\{0,1\}^s}\widetilde{\mathrm{eq}}(r,b)\,f(b)$.
- For every $r \in F^s$, the counted construction `eqTableCounted` on the list $(r_1,\dots,r_s)$
  returns exactly the ordered doubling list `eqTable` of length $2^s$, whose entries as a multiset
  are the values $\widetilde{\mathrm{eq}}(r,b)$ for $b\in\{0,1\}^s$, and charges at most $3\cdot2^s$
  field operations (one subtraction and two multiplications per old entry).

Source: Srinath Setty, "Spartan: Efficient and General-Purpose zkSNARKs without Trusted Setup",
CRYPTO (2020), IACR ePrint 2019/550, §2.2 for the multilinear extension and the equality indicator,
and §7.2 for the asymptotic table bound.

Source: Binyi Chen, Benedikt Bünz, Dan Boneh and Zhenfei Zhang, "HyperPlonk: Plonk with Linear-Time
Prover and High-Degree Custom Gates", EUROCRYPT (2023), IACR ePrint 2022/1355, §3.2 for the
coordinate product.

The precise operation count is for the doubling routine specified here; the cited table bound is
asymptotic. -/
public theorem multilinear_equality_polynomial
    {s : ℕ} (hs : 1 ≤ s) {F : Type*} [Field F] :
    (∀ v : Fin s ⊕ Fin s, MvPolynomial.degreeOf v (eqPoly (s := s) (F := F)) ≤ 1)
    ∧ (∀ x y : Fin s → F,
      MvPolynomial.eval (Sum.elim x y) (eqPoly (s := s) (F := F)) = equalityPoly x y)
    ∧ (∀ a b : Fin s → Bool,
      equalityPoly (boolVec a) (boolVec b) = (if a = b then (1 : F) else 0))
    ∧ (∀ f : (Fin s → Bool) → Bool, ∀ r : Fin s → F,
      multilinearExt f r
        = ∑ b : Fin s → Bool, equalityPoly r (boolVec b) * (if f b then (1 : F) else 0))
    ∧ (∀ f : (Fin s → Bool) → F, ∀ r : Fin s → F,
      Cslib.Complexity.DecomposableLookupTables.tableMultilinearExt f r
        = ∑ b : Fin s → Bool, equalityPoly r (boolVec b) * f b)
    ∧ (∀ r : Fin s → F,
      ((↑((eqTableCounted (List.ofFn r)).1) : Multiset F)
        = Finset.univ.val.map (fun b : Fin s → Bool => equalityPoly r (boolVec b)))
      ∧ ((eqTableCounted (List.ofFn r)).1.length = 2 ^ s)
      ∧ ((eqTableCounted (List.ofFn r)).1 = eqTable (List.ofFn r))
      ∧ ((eqTableCounted (List.ofFn r)).2 ≤ 3 * 2 ^ s))
    := by
  cases s with
  | zero => exact (Nat.not_succ_le_zero 0 hs).elim
  | succ s =>
    refine ⟨multilinear, evaluation, boolean, boolean_extension, field_extension, ?_⟩
    intro r
    obtain ⟨h₁, h₂, h₃⟩ := table_fold (List.ofFn r) [1] 0
    change (eqTableCounted (List.ofFn r)).1 = eqTable (List.ofFn r) at h₁
    have hl : (eqTableCounted (List.ofFn r)).1.length = 2 ^ (s + 1) := by
      simpa [eqTableCounted] using h₂
    have hc : (eqTableCounted (List.ofFn r)).2 + 3 = 3 * 2 ^ (s + 1) := by
      simpa [eqTableCounted] using h₃
    refine ⟨?_, hl, h₁, ?_⟩
    · rw [h₁]
      exact table_weights r
    · omega

end MetaMathlibExt.ComputerScience.EqualityPoly
