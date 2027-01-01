/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.EpistasisPropagation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Effective rate of a two-port module as a function of one internal reaction

Suppose the rates are nonnegative with zero diagonal and satisfy detailed balance with
positive weights. Let the two-port module `K` have distinct ports `p`, `q` and a nonsingular
internal block. For distinct `a`, `b` in the module or its ports, replacing the forward rate
by `z > 0` and preserving balance makes the effective rate `p → q` a linear-fractional
function of `z`.
-/

@[expose] public section

namespace WantedExt.Biology.EpistasisPropagationWanted

open Finset Matrix

section ReplaceRate

variable {V : Type*} [DecidableEq V]

/-- **Replacing one reversible reaction.** At distinct indices `a`, `b`, assign `z` and
`z * w a / w b` to the forward and reverse entries of `r` and leave all other entries alone.
For positive weights and `z > 0` this preserves detailed balance of a balanced pair. The
invertibility and fractional formulas below also assume a nonsingular starting block.
For a module `I`, `replaceModule k w I a b z` is `replaceRate (reducedRate k I) w a b z`.

Source: derived here. -/
noncomputable def replaceRate (r : V → V → ℝ) (w : V → ℝ) (a b : V) (z : ℝ) : V → V → ℝ :=
  fun i j => if i = a ∧ j = b then z else if i = b ∧ j = a then z * w a / w b else r i j

theorem replaceRate_nonneg (r : V → V → ℝ) (w : V → ℝ) (a b : V) (hr : ∀ i j, 0 ≤ r i j)
    (hw : ∀ i, 0 < w i) {z : ℝ} (hz : 0 ≤ z) (i j : V) : 0 ≤ replaceRate r w a b z i j := by
  unfold replaceRate
  split_ifs
  · exact hz
  · exact div_nonneg (mul_nonneg hz (hw a).le) (hw b).le
  · exact hr i j

theorem replaceRate_diag (r : V → V → ℝ) (w : V → ℝ) (a b : V) (hdiag : ∀ i, r i i = 0)
    (hab : a ≠ b) (z : ℝ) (i : V) : replaceRate r w a b z i i = 0 := by
  unfold replaceRate
  split_ifs with h1 h2
  · exact absurd (h1.1.symm.trans h1.2) hab
  · exact absurd (h2.2.symm.trans h2.1) hab
  · exact hdiag i

theorem replaceRate_balance (r : V → V → ℝ) (w : V → ℝ) (a b : V) (hw : ∀ i, 0 < w i)
    (hbalance : ∀ i j, r i j * w i = r j i * w j) (hab : a ≠ b) (z : ℝ) (i j : V) :
    replaceRate r w a b z i j * w i = replaceRate r w a b z j i * w j := by
  have hwb := (hw b).ne'
  by_cases h1 : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h1
    simp [replaceRate, hab.symm]
    field_simp
  by_cases h2 : i = b ∧ j = a
  · obtain ⟨rfl, rfl⟩ := h2
    simp [replaceRate, hab]
    field_simp
  have h3 : ¬ (j = a ∧ i = b) := fun h => h2 ⟨h.2, h.1⟩
  have h4 : ¬ (j = b ∧ i = a) := fun h => h1 ⟨h.2, h.1⟩
  simp only [replaceRate, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  exact hbalance i j

theorem replaceRate_self (r : V → V → ℝ) (w : V → ℝ) (a b : V) (hw : ∀ i, 0 < w i)
    (hbalance : ∀ i j, r i j * w i = r j i * w j) :
    replaceRate r w a b (r a b) = r := by
  funext i j
  unfold replaceRate
  split_ifs with h1 h2
  · rw [h1.1, h1.2]
  · rw [h2.1, h2.2, hbalance a b, mul_div_cancel_right₀ _ (hw b).ne']
  · rfl

/-- The vector `e_b - e_a`. -/
private noncomputable def uVec (a b : V) : V → ℝ :=
  fun i => (if i = b then 1 else 0) - (if i = a then 1 else 0)

/-- The vector `e_a - (w a / w b) e_b`. -/
private noncomputable def vVec (w : V → ℝ) (a b : V) : V → ℝ :=
  fun i => (if i = a then 1 else 0) - w a / w b * (if i = b then 1 else 0)

private lemma vVec_mul (w : V → ℝ) {a b : V} (hab : a ≠ b) (hwb : w b ≠ 0) (i : V) :
    vVec w a b i * w i = -(w a) * uVec a b i := by
  unfold vVec uVec
  by_cases ha : i = a
  · subst ha
    simp [hab]
  · by_cases hb : i = b
    · subst hb
      simp [ha]
      field_simp
    · simp [ha, hb]

end ReplaceRate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The generator update `(z - y) • uVec ⊗ vVec` has rank at most one. -/
private lemma generator_replaceRate (r : V → V → ℝ) (w : V → ℝ) (a b : V) (y : ℝ) (hab : a ≠ b)
    (hwb : w b ≠ 0) (hrab : r a b = y) (hba : r b a * w b = y * w a) (z : ℝ) (i j : V) :
    generator (replaceRate r w a b z) i j =
      generator r i j + (z - y) * (uVec a b i * vVec w a b j) := by
  have hba' : r b a = y * w a / w b := by rw [eq_div_iff hwb]; exact hba
  by_cases hij : i = j
  · subst hij
    have hrow : ∀ l, replaceRate r w a b z i l = r i l +
        ((if l = b then (if i = a then z - y else 0) else 0) +
          (if l = a then (if i = b then (z - y) * (w a / w b) else 0) else 0)) := by
      intro l
      unfold replaceRate
      by_cases h1 : i = a
      · subst h1
        by_cases h2 : l = b
        · subst h2
          simp [hab.symm, hrab]
        · simp [h2, hab]
      · by_cases h3 : i = b
        · subst h3
          by_cases h4 : l = a
          · subst h4
            simp [hab, hab.symm, hba']
            ring
          · simp [h1, h4]
        · simp [h1, h3]
    simp only [generator, ite_true, hrow, sum_add_distrib, sum_ite_eq', mem_univ, uVec, vVec]
    by_cases h1 : i = a
    · subst h1
      simp [hab]
      ring
    · by_cases h2 : i = b
      · subst h2
        simp [h1]
        ring
      · simp [h1, h2]
  · simp only [generator, ite_eq_right hij, replaceRate, uVec, vVec]
    by_cases h1 : j = a ∧ i = b
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hab, hab.symm, hrab]
    by_cases h2 : j = b ∧ i = a
    · obtain ⟨rfl, rfl⟩ := h2
      simp [hab, hab.symm, hba']
      ring
    rw [ite_eq_right h1, ite_eq_right h2]
    by_cases hia : i = a
    · subst hia
      have hjb : j ≠ b := fun h => h2 ⟨h, rfl⟩
      simp [Ne.symm hij, hjb, hab]
    · by_cases hib : i = b
      · subst hib
        have hja : j ≠ a := fun h => h1 ⟨h, rfl⟩
        simp [hia, Ne.symm hij, hja]
      · simp [hia, hib]

/-- The update of rank at most one of the internal matrix, applied to a vector. -/
private lemma internalMatrix_replaceRate_mulVec (r : V → V → ℝ) (w : V → ℝ) (K : Finset V)
    (a b : V) (y : ℝ) (hab : a ≠ b) (hwb : w b ≠ 0) (hrab : r a b = y)
    (hba : r b a * w b = y * w a) (z : ℝ) (x : K → ℝ) :
    internalMatrix (replaceRate r w a b z) K *ᵥ x = internalMatrix r K *ᵥ x +
      ((z - y) * ((fun i : K => vVec w a b i) ⬝ᵥ x)) • fun i : K => uVec a b i := by
  ext i
  simp only [mulVec, dotProduct, internalMatrix, submatrix_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, generator_replaceRate r w a b y hab hwb hrab hba z, add_mul, sum_add_distrib,
    mul_sum, sum_mul]
  congr 1
  exact sum_congr rfl fun j _ => by ring

private lemma eq_zero_of_mulVec_eq_zero' {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : A.det ≠ 0) {x : n → ℝ} (hx : A *ᵥ x = 0) : x = 0 := by
  have := congrArg (A⁻¹ *ᵥ ·) hx
  simpa [mulVec_mulVec, nonsing_inv_mul _ h.isUnit] using this

/-- The quadratic form of `internalMatrix k K * diag w` is nonpositive for a nonnegative `k` with
zero diagonal in detailed balance with positive weights `w`. -/
private lemma quad_nonpos (k : V → V → ℝ) (w : V → ℝ) (K : Finset V)
    (hk : ∀ i j, 0 ≤ k i j) (hdiag : ∀ i, k i i = 0) (hw : ∀ i, 0 < w i)
    (hbal : ∀ i j, k i j * w i = k j i * w j) (ξ : K → ℝ) :
    ξ ⬝ᵥ (internalMatrix k K *ᵥ fun v => w v * ξ v) ≤ 0 := by
  have key : ∀ u v : K, internalMatrix k K u v * w v =
      k u v * w u - if u = v then w u * ∑ l, k u l else 0 := by
    intro u v
    by_cases h : u = v
    · subst h
      simp [internalMatrix, generator, hdiag]
      ring
    · have h' : (u : V) ≠ v := fun e => h (Subtype.ext e)
      simp [internalMatrix, generator, h', h, hbal]
  have expand : ξ ⬝ᵥ (internalMatrix k K *ᵥ fun v => w v * ξ v) =
      ∑ u : K, ∑ v : K, k u v * w u * ξ u * ξ v - ∑ u : K, w u * (∑ l, k u l) * ξ u ^ 2 := by
    simp only [dotProduct, mulVec]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    have : ∀ v : K, ξ u * (internalMatrix k K u v * (w v * ξ v)) =
        k u v * w u * ξ u * ξ v - if u = v then w u * (∑ l, k u l) * ξ u ^ 2 else 0 := by
      intro v
      rw [show ξ u * (internalMatrix k K u v * (w v * ξ v)) =
        (internalMatrix k K u v * w v) * ξ u * ξ v by ring, key]
      split_ifs with h
      · subst h
        ring
      · ring
    rw [mul_sum, sum_congr rfl fun v _ => this v, sum_sub_distrib, sum_ite_eq,
      ite_eq_left (mem_univ _)]
  rw [expand]
  have h1 : 2 * ∑ u : K, ∑ v : K, k u v * w u * ξ u * ξ v ≤
      ∑ u : K, ∑ v : K, k u v * w u * ξ u ^ 2 + ∑ u : K, ∑ v : K, k u v * w u * ξ v ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    gcongr with u _ v _
    nlinarith [mul_nonneg (mul_nonneg (hk u v) (hw u).le) (sq_nonneg (ξ u - ξ v))]
  have h2 : ∑ u : K, ∑ v : K, k u v * w u * ξ v ^ 2 =
      ∑ u : K, ∑ v : K, k u v * w u * ξ u ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hbal]
  have h3 : ∀ u : K, ∑ v : K, k u v * w u * ξ u ^ 2 ≤ w u * (∑ l, k u l) * ξ u ^ 2 := by
    intro u
    have hs : ∑ v : K, k u v ≤ ∑ l, k u l := by
      rw [sum_coe_sort K (k u)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ K) fun l _ _ => hk u l
    have := mul_le_mul_of_nonneg_right hs (mul_nonneg (hw u).le (sq_nonneg (ξ u)))
    rw [← sum_mul, ← sum_mul]
    linarith
  have h4 := sum_le_sum fun u (_ : u ∈ univ) => h3 u
  linarith

/-- For nonnegative rates with zero diagonal and detailed balance with positive weights,
replacing the rate between distinct indices by `z > 0` and preserving balance keeps an
initially nonsingular internal block injective. -/
private lemma eq_zero_of_replaceRate_mulVec (r : V → V → ℝ) (w : V → ℝ) (K : Finset V)
    (a b : V) (y : ℝ) (hr : ∀ i j, 0 ≤ r i j) (hdiag : ∀ i, r i i = 0) (hw : ∀ i, 0 < w i)
    (hbalance : ∀ i j, r i j * w i = r j i * w j) (hab : a ≠ b) (hrab : r a b = y)
    (hdet : (internalMatrix r K).det ≠ 0) {z : ℝ} (hz : 0 < z) {x : K → ℝ}
    (hx : internalMatrix (replaceRate r w a b z) K *ᵥ x = 0) : x = 0 := by
  have hwb : w b ≠ 0 := (hw b).ne'
  have hba : r b a * w b = y * w a := by rw [← hrab]; exact (hbalance a b).symm
  set u : K → ℝ := fun i => uVec a b i with hu
  set v : K → ℝ := fun i => vVec w a b i with hv
  set ξ : K → ℝ := fun i => x i / w i with hξ
  have hxξ : (fun i : K => w i * ξ i) = x := by
    funext i
    simp only [hξ]
    field_simp [(hw i).ne']
  have hvx : v ⬝ᵥ x = -(w a) * (ξ ⬝ᵥ u) := by
    simp only [dotProduct, mul_sum, hv, hu, hξ]
    refine sum_congr rfl fun i _ => ?_
    have := vVec_mul w hab hwb (i : V)
    field_simp [(hw i).ne']
    linear_combination x i * this
  -- the network with the reaction removed
  have h0 := quad_nonpos (replaceRate r w a b 0) w K (replaceRate_nonneg r w a b hr hw le_rfl)
    (replaceRate_diag r w a b hdiag hab 0) hw (replaceRate_balance r w a b hw hbalance hab 0) ξ
  rw [hxξ, internalMatrix_replaceRate_mulVec r w K a b y hab hwb hrab hba, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at h0
  rw [internalMatrix_replaceRate_mulVec r w K a b y hab hwb hrab hba] at hx
  have hx' := congrArg (ξ ⬝ᵥ ·) hx
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hx'
  rw [← hv, ← hu, hvx] at h0 hx'
  have hsq : z * w a * (ξ ⬝ᵥ u) ^ 2 ≤ 0 := by nlinarith
  have hs : ξ ⬝ᵥ u = 0 := by
    have hpos : 0 < z * w a := mul_pos hz (hw a)
    have h2 : (ξ ⬝ᵥ u) ^ 2 ≤ 0 := by
      by_contra hc
      linarith [mul_pos hpos (not_le.mp hc)]
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _))
  rw [← hv, ← hu, hvx, hs] at hx
  simp only [mul_zero, zero_smul, add_zero] at hx
  exact eq_zero_of_mulVec_eq_zero' hdet hx

/-- The inverse of a matrix that is detailed-balanced with respect to `d` is detailed-balanced
too. -/
private lemma inv_balance {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (d : n → ℝ) (hA : IsUnit A.det) (hbal : ∀ i j, A i j * d j = d i * A j i) (i j : n) :
    A⁻¹ i j * d j = d i * A⁻¹ j i := by
  have h1 : A * diagonal d = diagonal d * Aᵀ := by
    ext i j
    simp [mul_diagonal, diagonal_mul, hbal]
  have h2 : Aᵀ * A⁻¹ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul _ hA, transpose_one]
  have h3 : A⁻¹ * diagonal d = diagonal d * A⁻¹ᵀ := by
    calc A⁻¹ * diagonal d = A⁻¹ * diagonal d * (Aᵀ * A⁻¹ᵀ) := by rw [h2, Matrix.mul_one]
      _ = A⁻¹ * (diagonal d * Aᵀ) * A⁻¹ᵀ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * diagonal d) * A⁻¹ᵀ := by rw [h1]
      _ = diagonal d * A⁻¹ᵀ := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hA, Matrix.one_mul]
  have := congrFun (congrFun h3 i) j
  simpa [mul_diagonal, diagonal_mul] using this

omit [DecidableEq V] in
private lemma sum_eq_of_twoPort {K : Finset V} {p q : V} (hpq : p ≠ q) (hpK : p ∉ K)
    (hqK : q ∉ K) (f : V → ℝ) (hf : ∀ l, l ∉ K → l ≠ p → l ≠ q → f l = 0) :
    ∑ l, f l = ∑ l ∈ K, f l + f p + f q := by
  classical
  rw [← sum_subset (subset_univ (insert p (insert q K))) fun l _ hl => ?_]
  · rw [sum_insert (by simp [hpq, hpK]), sum_insert hqK]
    ring
  · simp only [mem_insert, not_or] at hl
    exact hf l hl.2.2 hl.1 hl.2.1

private lemma sum_uVec (a b : V) : ∑ l, uVec a b l = 0 := by
  simp [uVec, sum_sub_distrib]

/-- The reduced rate between two distinct external vertices in vector form. -/
private lemma reducedRate_eq_dot (k : V → V → ℝ) (K : Finset V) {p q : V} (hpK : p ∉ K)
    (hqK : q ∉ K) (hpq : p ≠ q) :
    reducedRate k K p q = k p q -
      (fun x : K => k x q) ⬝ᵥ ((internalMatrix k K)⁻¹ *ᵥ fun x : K => k p x) := by
  simp only [reducedRate, hpK, hqK, hpq, or_self, ↓reduceIte, dotProduct, mulVec, mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by ring

/-- Column sums of the internal matrix of a two-port module with zero diagonal. -/
private lemma internalMatrix_colsum (r : V → V → ℝ) (K : Finset V) {p q : V}
    (hdiag : ∀ i, r i i = 0) (hpq : p ≠ q) (hpK : p ∉ K) (hqK : q ∉ K)
    (hport : ∀ i ∈ K, ∀ j ∉ K, j ≠ p → j ≠ q → r i j = 0 ∧ r j i = 0) (y : K) :
    ∑ x : K, internalMatrix r K x y = -(r y p + r y q) := by
  have hterm : ∀ x : K, internalMatrix r K x y = r y x - if x = y then ∑ l, r y l else 0 := by
    intro x
    by_cases h : x = y
    · subst h
      simp [internalMatrix, generator, hdiag]
    · have h' : (x : V) ≠ y := fun e => h (Subtype.ext e)
      simp [internalMatrix, generator, h', h]
  rw [sum_congr rfl fun x _ => hterm x, sum_sub_distrib, sum_ite_eq' univ y,
    ite_eq_left (mem_univ _), sum_coe_sort K (r y),
    sum_eq_of_twoPort hpq hpK hqK (r y) fun l hl hlp hlq => (hport y y.2 l hl hlp hlq).1]
  ring

theorem det_internalMatrix_replaceRate_ne_zero (r : V → V → ℝ) (w : V → ℝ) (K : Finset V)
    (a b : V) (y : ℝ)
    (hr : ∀ i j, 0 ≤ r i j) (hdiag : ∀ i, r i i = 0) (hw : ∀ i, 0 < w i)
    (hbalance : ∀ i j, r i j * w i = r j i * w j)
    (hab : a ≠ b) (hrab : r a b = y) (hdet : (internalMatrix r K).det ≠ 0)
    {z : ℝ} (hz : 0 < z) :
    (internalMatrix (replaceRate r w a b z) K).det ≠ 0 := by
  intro h
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.mpr h
  exact hx0 (eq_zero_of_replaceRate_mulVec r w K a b y hr hdiag hw hbalance hab hrab hdet hz hx)

theorem reducedRate_replaceRate_mobius (r : V → V → ℝ) (w : V → ℝ) (K : Finset V)
    (p q a b : V) (y : ℝ)
    (hr : ∀ i j, 0 ≤ r i j) (hdiag : ∀ i, r i i = 0) (hw : ∀ i, 0 < w i)
    (hbalance : ∀ i j, r i j * w i = r j i * w j) (hK : IsTwoPortModule r K p q)
    (hab : a ≠ b) (ha : a ∈ insert p (insert q K)) (hb : b ∈ insert p (insert q K))
    (hrab : r a b = y) (hdet : (internalMatrix r K).det ≠ 0) :
    ∃ l s : ℝ, 0 ≤ l ∧ 0 ≤ s ∧ (∀ z : ℝ, 0 < z → 0 < 1 + (z - y) * s) ∧
      ∀ z : ℝ, 0 < z → reducedRate (replaceRate r w a b z) K p q =
        reducedRate r K p q + (z - y) * l / (1 + (z - y) * s) := by
  obtain ⟨hpq, hpK, hqK, hport⟩ := hK
  have hK : IsTwoPortModule r K p q := ⟨hpq, hpK, hqK, hport⟩
  have hwb : w b ≠ 0 := (hw b).ne'
  have hba : r b a * w b = y * w a := by rw [← hrab]; exact (hbalance a b).symm
  have hU : IsUnit (internalMatrix r K).det := hdet.isUnit
  set M := internalMatrix r K with hM
  set G := M⁻¹ with hG
  set u : K → ℝ := fun i => uVec a b i with hu
  set v : K → ℝ := fun i => vVec w a b i with hv
  set X := G *ᵥ u with hX
  set σ := v ⬝ᵥ X with hσ
  set α : K → ℝ := fun i => r i q with hα
  set α' : K → ℝ := fun i => r i p with hα'
  set β : K → ℝ := fun i => r p i with hβ
  set ξ := G *ᵥ β with hξ
  set l := (uVec a b q - α ⬝ᵥ X) * (vVec w a b p - v ⬝ᵥ ξ) with hl_def
  have hMX : M *ᵥ X = u := by rw [hX, mulVec_mulVec, hG, mul_nonsing_inv _ hU, one_mulVec]
  have hupd : ∀ z (x : K → ℝ), internalMatrix (replaceRate r w a b z) K *ᵥ x =
      M *ᵥ x + ((z - y) * (v ⬝ᵥ x)) • u :=
    fun z x => internalMatrix_replaceRate_mulVec r w K a b y hab hwb hrab hba z x
  -- `1 + (z - y) σ` does not vanish
  have hne : ∀ z : ℝ, 0 < z → 1 + (z - y) * σ ≠ 0 := by
    intro z hz h
    have hXz : internalMatrix (replaceRate r w a b z) K *ᵥ X = 0 := by
      rw [hupd, hMX, ← hσ]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination u i * h
    have hX0 := eq_zero_of_replaceRate_mulVec r w K a b y hr hdiag hw hbalance hab hrab hdet hz hXz
    rw [hσ, hX0, dotProduct_zero] at h
    simp at h
  -- `σ ≥ 0` by the quadratic form
  have hσ0 : 0 ≤ σ := by
    set ξ0 : K → ℝ := fun i => X i / w i with hξ0
    have hwξ : (fun i : K => w i * ξ0 i) = X := by
      funext i
      simp only [hξ0]
      field_simp [(hw i).ne']
    have hq := quad_nonpos r w K hr hdiag hw hbalance ξ0
    rw [hwξ, hMX] at hq
    have e : σ = -(w a) * (ξ0 ⬝ᵥ u) := by
      simp only [hσ, dotProduct, mul_sum, hv, hu, hξ0]
      refine sum_congr rfl fun i _ => ?_
      have := vVec_mul w hab hwb (i : V)
      field_simp [(hw i).ne']
      linear_combination X i * this
    rw [e]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hw a]) hq
  -- positivity of `1 + (z - y) σ`
  have hpos1 : ∀ z : ℝ, 0 < z → 0 < 1 + (z - y) * σ := by
    intro z hz
    by_contra hle
    replace hle := not_lt.mp hle
    have hσp : 0 < σ := by
      rcases hσ0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hle
        linarith
    have hz1 : 0 < y - 1 / σ := by
      have h1 : 1 ≤ (y - z) * σ := by linarith
      have h2 : 1 / σ ≤ y - z := by rw [div_le_iff₀ hσp]; linarith
      linarith
    refine hne _ hz1 ?_
    rw [show y - 1 / σ - y = -(1 / σ) by ring, neg_mul, one_div, inv_mul_cancel₀ hσp.ne']
    norm_num
  -- `l ≥ 0` by detailed balance and the two-port structure
  have hvp : vVec w a b p = -(w a / w p) * uVec a b p := by
    have := vVec_mul w hab hwb p
    field_simp [(hw p).ne']
    linear_combination this
  have hGbal : ∀ i j : K, G i j * w j = w i * G j i := by
    refine inv_balance M (fun i : K => w i) hU ?_
    intro i j
    by_cases h : i = j
    · subst h
      ring
    · have h' : (i : V) ≠ j := fun e => h (Subtype.ext e)
      simp only [hM, internalMatrix, submatrix_apply, generator, h', Ne.symm h', ↓reduceIte]
      linear_combination hbalance j i
  have hvξ : v ⬝ᵥ ξ = -(w a / w p) * (α' ⬝ᵥ X) := by
    simp only [hξ, hX, dotProduct, mulVec, mul_sum]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    simp only [hv, hβ, hα', hu]
    have e1 : vVec w a b i = -(w a) * uVec a b i / w i := by
      rw [eq_div_iff (hw i).ne']
      exact vVec_mul w hab hwb i
    have e2 : G i j = w i * G j i / w j := by
      rw [eq_div_iff (hw j).ne']
      exact hGbal i j
    have e3 : r p j = r j p * w j / w p := by
      rw [eq_div_iff (hw p).ne']
      exact hbalance p j
    have hwi := (hw i).ne'
    have hwj := (hw j).ne'
    have hwp := (hw p).ne'
    rw [e1, e2, e3]
    field_simp
  have hvan : ∀ l, l ∉ K → l ≠ p → l ≠ q → uVec a b l = 0 := by
    intro l hl hlp hlq
    have hla : l ≠ a := by
      rintro rfl
      simp [hl, hlp, hlq] at ha
    have hlb : l ≠ b := by
      rintro rfl
      simp [hl, hlp, hlq] at hb
    simp [uVec, hla, hlb]
  have hsumU : ∑ x : K, u x + uVec a b p + uVec a b q = 0 := by
    have h1 := sum_eq_of_twoPort hpq hpK hqK (uVec a b) hvan
    rw [sum_uVec] at h1
    rw [show ∑ x : K, u x = ∑ x ∈ K, uVec a b x from sum_coe_sort K (uVec a b)]
    linarith
  have hsumMX : ∑ x : K, u x = -∑ j : K, (r j p + r j q) * X j := by
    calc ∑ x : K, u x = ∑ x : K, ∑ j : K, M x j * X j := by
          rw [← hMX]
          rfl
      _ = ∑ j : K, (∑ x : K, M x j) * X j := by
          rw [sum_comm]
          simp only [sum_mul]
      _ = ∑ j : K, (-(r j p + r j q)) * X j := by
          refine sum_congr rfl fun j _ => ?_
          rw [hM, internalMatrix_colsum r K hdiag hpq hpK hqK hport j]
      _ = -∑ j : K, (r j p + r j q) * X j := by simp only [neg_mul, sum_neg_distrib]
  have hsum : (uVec a b p - α' ⬝ᵥ X) + (uVec a b q - α ⬝ᵥ X) = 0 := by
    have : α' ⬝ᵥ X + α ⬝ᵥ X = ∑ j : K, (r j p + r j q) * X j := by
      simp only [hα', hα, dotProduct, ← sum_add_distrib, add_mul]
    linarith
  have hl : 0 ≤ l := by
    have e : l = (w a / w p) * (uVec a b q - α ⬝ᵥ X) ^ 2 := by
      rw [hl_def, hvp, hvξ]
      linear_combination (-(w a / w p) * (uVec a b q - α ⬝ᵥ X)) * hsum
    rw [e]
    exact mul_nonneg (div_nonneg (hw a).le (hw p).le) (sq_nonneg _)
  refine ⟨l, σ, hl, hσ0, hpos1, fun z hz => ?_⟩
  -- the linear-fractional formula
  have hdz := det_internalMatrix_replaceRate_ne_zero r w K a b y hr hdiag hw hbalance hab hrab
    hdet hz
  have hgen : ∀ i j, i ≠ j →
      replaceRate r w a b z j i = r j i + (z - y) * (uVec a b i * vVec w a b j) := by
    intro i j hij
    have := generator_replaceRate r w a b y hab hwb hrab hba z i j
    simpa [generator, hij] using this
  have hpqz : replaceRate r w a b z p q = r p q + (z - y) * (uVec a b q * vVec w a b p) :=
    hgen q p (Ne.symm hpq)
  have hαz : (fun x : K => replaceRate r w a b z x q) = α + ((z - y) * uVec a b q) • v := by
    funext x
    have hxq : q ≠ (x : V) := fun e => hqK (by rw [e]; exact x.2)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hα, hv]
    rw [hgen q x hxq]
    ring
  have hβz : (fun x : K => replaceRate r w a b z p x) = β + ((z - y) * vVec w a b p) • u := by
    funext x
    have hxp : (x : V) ≠ p := fun e => hpK (by rw [← e]; exact x.2)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hβ, hu]
    rw [hgen x p hxp]
    ring
  set Mz := internalMatrix (replaceRate r w a b z) K with hMz
  have hred_z : reducedRate (replaceRate r w a b z) K p q =
      (r p q + (z - y) * (uVec a b q * vVec w a b p)) -
        (α + ((z - y) * uVec a b q) • v) ⬝ᵥ (Mz⁻¹ *ᵥ (β + ((z - y) * vVec w a b p) • u)) := by
    rw [reducedRate_eq_dot _ K hpK hqK hpq, hpqz, hαz, hβz]
  have hred : reducedRate r K p q = r p q - α ⬝ᵥ ξ := reducedRate_eq_dot r K hpK hqK hpq
  set ξ' := Mz⁻¹ *ᵥ (β + ((z - y) * vVec w a b p) • u) with hξ'
  have hMξ' : Mz *ᵥ ξ' = β + ((z - y) * vVec w a b p) • u := by
    rw [hξ', mulVec_mulVec, mul_nonsing_inv _ hdz.isUnit, one_mulVec]
  rw [hMz, hupd] at hMξ'
  set t := v ⬝ᵥ ξ' with ht_def
  have hξ'eq : ξ' = ξ + ((z - y) * (vVec w a b p - t)) • X := by
    have h1 : M *ᵥ ξ' = β + ((z - y) * (vVec w a b p - t)) • u := by
      rw [eq_sub_of_add_eq hMξ']
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 := congrArg (G *ᵥ ·) h1
    simp only [hG, mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec, mulVec_add,
      mulVec_smul] at h2
    exact h2
  have ht : t = v ⬝ᵥ ξ + (z - y) * (vVec w a b p - t) * σ := by
    conv_lhs => rw [ht_def, hξ'eq]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hαξ' : α ⬝ᵥ ξ' = α ⬝ᵥ ξ + (z - y) * (vVec w a b p - t) * (α ⬝ᵥ X) := by
    rw [hξ'eq, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hD := hne z hz
  have key : (z - y) * l / (1 + (z - y) * σ) =
      (uVec a b q - α ⬝ᵥ X) * ((z - y) * (vVec w a b p - t)) := by
    rw [hl_def, div_eq_iff hD]
    linear_combination (z - y) * (uVec a b q - α ⬝ᵥ X) * ht
  rw [hred_z, hred, add_dotProduct, smul_dotProduct, smul_eq_mul, ← ht_def, hαξ', key]
  ring

theorem reducedRate_replaceRate_bounds (r : V → V → ℝ) (w : V → ℝ) (K : Finset V)
    (p q a b : V) (y : ℝ)
    (hr : ∀ i j, 0 ≤ r i j) (hdiag : ∀ i, r i i = 0) (hw : ∀ i, 0 < w i)
    (hbalance : ∀ i j, r i j * w i = r j i * w j) (hK : IsTwoPortModule r K p q)
    (hab : a ≠ b) (ha : a ∈ insert p (insert q K)) (hb : b ∈ insert p (insert q K))
    (hy : 0 < y) (hrab : r a b = y) (hdet : (internalMatrix r K).det ≠ 0)
    (hpos : 0 < reducedRate r K p q)
    (hnonneg : ∀ z : ℝ, 0 < z → 0 ≤ reducedRate (replaceRate r w a b z) K p q) :
    let g := fun z => reducedRate (replaceRate r w a b z) K p q
    let C := deriv g y * y / g y
    let H := deriv (deriv g) y * y ^ 2 / g y
    ContDiffAt ℝ 2 g y ∧ (0 ≤ C ∧ C ≤ 1) ∧ (-2 * C * (1 - C) ≤ H ∧ H ≤ 0) ∧
      (C = 0 → deriv g y = 0 ∧ deriv (deriv g) y = 0) := by
  intro g C H
  obtain ⟨l, s, hl, hs, hD, hform⟩ := reducedRate_replaceRate_mobius r w K p q a b y hr hdiag hw
    hbalance hK hab ha hb hrab hdet
  set gy := reducedRate r K p q with hgy_def
  set f : ℝ → ℝ := fun z => gy + (z - y) * l / (1 + (z - y) * s) with hf
  have hev : g =ᶠ[nhds y] f := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact hform z hz
  have hgy : g y = gy := by
    rw [hev.eq_of_nhds]
    simp [hf]
  have hdl : ∀ z : ℝ, HasDerivAt (fun z => 1 + (z - y) * s) s z := by
    intro z
    convert (((hasDerivAt_id' z).sub_const y).mul_const s).const_add 1 using 1
    ring
  have hf' : ∀ z, 0 < z → HasDerivAt f (l / (1 + (z - y) * s) ^ 2) z := by
    intro z hz
    have hc : HasDerivAt (fun z => (z - y) * l) l z := by
      convert ((hasDerivAt_id' z).sub_const y).mul_const l using 1
      ring
    have := (hc.fun_div (hdl z) (hD z hz).ne').const_add gy
    convert this using 1
    field_simp
    ring
  have hderiv_ev : deriv g =ᶠ[nhds y] fun z => l / (1 + (z - y) * s) ^ 2 := by
    filter_upwards [hev.deriv, Ioi_mem_nhds hy] with z h1 hz
    rw [h1, (hf' z hz).deriv]
  have hd1 : deriv g y = l := by
    rw [hderiv_ev.eq_of_nhds]
    simp
  have hd2 : deriv (deriv g) y = -2 * l * s := by
    rw [hderiv_ev.deriv_eq]
    have : HasDerivAt (fun z => l / (1 + (z - y) * s) ^ 2) (-2 * l * s) y := by
      convert (hasDerivAt_const y l).fun_div ((hdl y).pow 2) (by simp) using 1
      simp
      ring
    exact this.deriv
  have hcd : ContDiffAt ℝ 2 g y := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    fun_prop (disch := simp)
  have hgy_pos : 0 < gy := hpos
  have hφ : 0 ≤ gy * (1 - y * s) - y * l := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have hc1 : 0 < 2 * (gy * s + l + 1) := by nlinarith [mul_nonneg hgy_pos.le hs]
    set z := min (y / 2) (-(gy * (1 - y * s) - y * l) / (2 * (gy * s + l + 1))) with hz_def
    have hz0 : 0 < z := lt_min (by linarith) (div_pos (by linarith) hc1)
    have hz2 : z * (2 * (gy * s + l + 1)) ≤ -(gy * (1 - y * s) - y * l) :=
      (le_div_iff₀ hc1).mp (min_le_right _ _)
    have hDz := hD z hz0
    have hg := hnonneg z hz0
    rw [hform z hz0] at hg
    have hφz : 0 ≤ gy * (1 + (z - y) * s) + (z - y) * l := by
      have := mul_nonneg hg hDz.le
      rwa [add_mul, div_mul_cancel₀ _ hDz.ne'] at this
    nlinarith
  have hC : C = l * y / gy := by simp only [C, hd1, hgy]
  have hH : H = -2 * l * s * y ^ 2 / gy := by simp only [H, hd2, hgy]
  rw [hC, hH]
  refine ⟨hcd, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (mul_nonneg hl hy.le) hgy_pos.le
  · rw [div_le_one hgy_pos]
    nlinarith [mul_nonneg (mul_nonneg hgy_pos.le hy.le) hs]
  · have e : -2 * l * s * y ^ 2 / gy - -2 * (l * y / gy) * (1 - l * y / gy) =
        2 * l * y / gy ^ 2 * (gy * (1 - y * s) - y * l) := by
      field_simp
      ring
    have : 0 ≤ 2 * l * y / gy ^ 2 * (gy * (1 - y * s) - y * l) :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hl) hy.le) (sq_nonneg gy)) hφ
    linarith
  · have e : -2 * l * s * y ^ 2 / gy = -(2 * l * s * y ^ 2 / gy) := by ring
    rw [e, neg_nonpos]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hl) hs) (sq_nonneg y))
      hgy_pos.le
  · intro hC0
    have hl0 : l = 0 := by
      rcases div_eq_zero_iff.mp hC0 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact h
        · exact absurd h hy.ne'
      · exact absurd h hgy_pos.ne'
    exact ⟨by rw [hd1, hl0], by rw [hd2, hl0]; ring⟩

end WantedExt.Biology.EpistasisPropagationWanted
