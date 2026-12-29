/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.RowInitial.LinearForms
public import MathlibExt.Algebra.RowInitial.Degree
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# A determinant in the ideal of two-minors

Column `i` supplies a family of coefficient vectors summing to zero. Modulo the
minors we may use row `i` throughout column `i`, since each permutation term uses
each row once. The resulting matrix has zero column sums.
-/

open MvPolynomial Finset Equiv

namespace RowInitial

section Exchange

variable {ι α R : Type*} [Fintype ι] [CommMonoid R]

private lemma swap_prod [DecidableEq ι] (F : ι → α → R)
    (hex : ∀ i j x y, F i x * F j y = F j x * F i y)
    (a : ι → α) (i j : ι) (hne : i ≠ j) :
    ∏ t, F (swap i j t) (a t) = ∏ t, F t (a t) := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun t => F t (a t)) (mem_univ i),
    ← mul_prod_erase _ _ hj, ← mul_prod_erase _ (fun t => F t (a t)) hj,
    swap_apply_left, swap_apply_right, ← mul_assoc, ← mul_assoc, hex j i]
  congr 1
  apply prod_congr rfl
  intro t ht
  rw [swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp ht).2).1 (mem_erase.mp ht).1]

private lemma perm_prod (F : ι → α → R) (hex : ∀ i j x y, F i x * F j y = F j x * F i y)
    (a : ι → α) (σ : Perm ι) : ∏ i, F (σ i) (a i) = ∏ i, F i (a i) := by
  classical
  induction σ using Perm.swap_induction_on with
  | one => rfl
  | swap_mul σ i j hne ih =>
    refine Eq.trans ?_ ih
    rw [← Equiv.prod_comp σ.symm, ← Equiv.prod_comp σ.symm (fun t => F (σ t) (a t))]
    simp only [Perm.mul_apply, apply_symm_apply]
    exact swap_prod F hex (fun t => a (σ.symm t)) i j hne

end Exchange

variable {K : Type*} [Field K] {m n : ℕ}

local notation "V" => Fin m × Fin n
local notation "P" => MvPolynomial V K

variable {L : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) K)}
  {o : MonomialOrder (Fin m × Fin n)} {M : Fin m × Fin n →₀ ℕ}
  {I : Ideal (MvPolynomial (Fin m × Fin n) K)}

private lemma exchange (h : ∀ i r j k, L i j * L r k - L i k * L r j ∈ I)
    (i r : Fin m) (x y : Fin n → K) :
    Ideal.Quotient.mk I (form L i x) * Ideal.Quotient.mk I (form L r y) =
      Ideal.Quotient.mk I (form L r x) * Ideal.Quotient.mk I (form L i y) := by
  let q := Ideal.Quotient.mk I
  have hh (j k) : q (L i j) * q (L r k) = q (L r j) * q (L i k) := by
    rw [mul_comm (q (L r j)), ← map_mul, ← map_mul]
    exact Ideal.Quotient.eq.mpr (h i r j k)
  simp only [form, smul_eq_C_mul, map_sum, map_mul, sum_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [mul_mul_mul_comm, mul_mul_mul_comm (q (C (x k))) (q (L r k)), hh]

/-- Let `I` contain all two-minors of `L` over a field. For a nonempty finite set `S` of
row indices, the square array with entry `form L j (b i j)` in row `j` and column `i` has
determinant in `I` if the coefficient vectors sum to zero in each column. -/
public theorem det_mem (h : ∀ i r j k, L i j * L r k - L i k * L r j ∈ I)
    {S : Finset (Fin m)} [Nonempty S] (b : S → S → Fin n → K) (hb : ∀ i, ∑ j, b i j = 0) :
    (Matrix.of fun j i : S => form L j (b i j)).det ∈ I := by
  let q := Ideal.Quotient.mk I
  let D := Matrix.of fun j i : S => q (form L i (b i j))
  have hd (i : S) : ∑ j, D j i = 0 := by
    change ∑ j, q (form L i (b i j)) = 0
    rw [← map_sum]
    simp only [form]
    rw [sum_comm]
    convert map_zero q using 2
    apply sum_eq_zero
    intro k _
    rw [← sum_smul]
    have hz := congrFun (hb i) k
    simp only [Finset.sum_apply, Pi.zero_apply] at hz
    rw [hz, zero_smul]
  have hz : D.transpose.mulVec (fun _ => 1) = 0 := by
    ext i
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.zero_apply]
      using hd i
  obtain ⟨i⟩ := ‹Nonempty S›
  have hdet := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hz (i := i) (one_mem _)
  rw [Matrix.det_transpose] at hdet
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [RingHom.map_det, ← hdet, Matrix.det_apply, Matrix.det_apply]
  apply sum_congr rfl
  intro σ _
  congr 1
  exact perm_prod (fun j : S => fun x => q (form L j x))
    (fun j k => exchange h j k) (fun i => b i (σ i)) σ

private lemma det_degree {ι : Type*} [Fintype ι] [DecidableEq ι] (o : MonomialOrder V)
    (B : Matrix ι ι P) (hd : ∀ i, B i i ≠ 0)
    (hlt : ∀ σ : Perm ι, σ ≠ 1 → (∀ i, B (σ i) i ≠ 0) →
      ∑ i, o.toSyn (o.degree (B (σ i) i)) < ∑ i, o.toSyn (o.degree (B i i))) :
    B.det ≠ 0 ∧ o.degree B.det = ∑ i, o.degree (B i i) := by
  let p (σ : Perm ι) := Perm.sign σ • ∏ i, B (σ i) i
  have hp : p 1 = ∏ i, B i i := by simp [p]
  have hn : p 1 ≠ 0 := hp.symm ▸ prod_ne_zero_iff.mpr (fun i _ => hd i)
  have he : o.degree (p 1) = ∑ i, o.degree (B i i) := by
    rw [hp, o.degree_prod (fun i _ => hd i)]
  rw [Matrix.det_apply, ← he]
  apply degree_sum_of_unique o (mem_univ _) p hn
  intro σ _ hσ hz
  have hnz (i : ι) : B (σ i) i ≠ 0 := by
    intro h
    have heq : ∏ j, B (σ j) j = 0 := prod_eq_zero (f := fun j => B (σ j) j) (mem_univ i) h
    exact hz (by unfold p; rw [heq, smul_zero])
  rw [he, map_sum]
  apply lt_of_le_of_lt _ (hlt σ hσ hnz)
  unfold p
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K, ← map_sum]
  exact o.degree_smul_le.trans o.degree_prod_le

private lemma sum_heads {S : Finset (Fin m)} (p : S → P)
    (hp : ∀ i : S, Hits o M i (p i)) :
    let e := ∑ i, o.degree (p i)
    e ≤ M ∧ ∀ i, ∑ j, e (i, j) ≤ 1 := by
  choose k hk he using hp
  let e := ∑ i, o.degree (p i)
  have eval (i : Fin m) (j : Fin n) : e (i, j) =
      if hi : i ∈ S then if k ⟨i, hi⟩ = j then 1 else 0 else 0 := by
    unfold e
    rw [Finsupp.finsetSum_apply]
    split
    next hi =>
      rw [sum_eq_single_of_mem (⟨i, hi⟩ : S) (mem_univ _)]
      · simp [he, Finsupp.single_apply]
      · intro r _ hr
        have hne : r.val ≠ i := fun heq => hr (Subtype.ext heq)
        simp [he, hne]
    next hi =>
      apply sum_eq_zero
      intro r _
      have hne : r.val ≠ i := fun heq => hi (heq ▸ r.property)
      simp [he, hne]
  constructor
  · rintro ⟨i, j⟩
    rw [eval]
    split
    next hi =>
      split
      next hj =>
        subst j
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hk ⟨i, hi⟩))
      next => exact Nat.zero_le _
    next => exact Nat.zero_le _
  · intro i
    change ∑ j, e (i, j) ≤ 1
    simp only [eval]
    by_cases hi : i ∈ S <;> simp [hi]

/-- Let `L` be row-linear over a field and let `I` contain all its two-minors. If no offsets
are feasible on `active L o M`, then some nonzero `g ∈ I` has leading exponent at most `M`
coordinatewise and total exponent at most one in each row. -/
public theorem exists_divisor (h : RowLinear L)
    (hI : ∀ i r j k, L i j * L r k - L i k * L r j ∈ I)
    (hf : ¬∃ u, Feasible L o M (active L o M) u) :
    ∃ g ∈ I, g ≠ 0 ∧ o.degree g ≤ M ∧ ∀ i, ∑ j, o.degree g (i, j) ≤ 1 := by
  let S := active L o M
  obtain ⟨hne, b, hb, hh, hlt⟩ := select_families h S rfl hf
  let B := Matrix.of fun j i : S => form L j (b i j)
  obtain ⟨hn, hd⟩ := det_degree o B (fun i => (hh i).ne_zero) hlt
  refine ⟨B.det, det_mem hI b hb, hn, ?_⟩
  rw [hd]
  exact sum_heads (fun i => B i i) hh

end RowInitial
