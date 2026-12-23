/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CurveAdeles.EulerCharacteristic
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic

/-!
# Finiteness of the adeles modulo constants and integral families

Let `O` be a family of `k`-subalgebras of a field `K`, as in
`MathlibExt.AlgebraicGeometry.CurveAdeles.EulerCharacteristic`. This file proves that the adeles of
`O` modulo the sum of the constant adeles and the integral families form a finite-dimensional space
over `k` when the family is covered by charts. The conditions are abstract; they are verified for
the local rings of a curve in `MathlibExt.AlgebraicGeometry.CurveAdeles.LocalRings`.

## Main definitions

* `CurveAdeles.IsLocalFamily`: two properties of local rings of dimension at most one with fraction
  field `K`.
* `CurveAdeles.IsChart`: a cofinite set of indices with a parameter, modelled on an affine open
  subset of a curve whose coordinate ring is finite over a polynomial ring `k[t]`, with `t⁻¹`
  vanishing at the other points.

## Main results

* `CurveAdeles.IsLocalFamily.finiteDimensional_coker`: the finiteness theorem.
-/

@[expose] public section

open Module Polynomial

namespace CurveAdeles

variable {k K X : Type*} [Field k] [Field K] [Algebra k K] {O : X → Subalgebra k K}

variable (O) in
/-- A family `O` of `k`-subalgebras of a field `K` such that, for every index `x` and every
`q ∈ O x` with `q⁻¹ ∉ O x`:

* `1 + q` is invertible in `O x`;
* for every `h` in `K`, the product `q ^ n * h` lies in `O x` for all large `n`. -/
structure IsLocalFamily : Prop where
  inv_one_add_mem : ∀ x, ∀ q ∈ O x, q⁻¹ ∉ O x → (1 + q)⁻¹ ∈ O x
  exists_pow_mul_mem : ∀ x, ∀ q ∈ O x, q⁻¹ ∉ O x → ∀ h : K, ∃ N, ∀ n ≥ N, q ^ n * h ∈ O x

namespace IsLocalFamily

variable (hO : IsLocalFamily O)
include hO

private theorem inv_one_add_mul_mem {x : X} {q o : K} (hq : q ∈ O x) (hq' : q⁻¹ ∉ O x)
    (ho : o ∈ O x) : (1 + q * o)⁻¹ ∈ O x := by
  by_cases h0 : o = 0
  · simp [h0]
  · refine hO.inv_one_add_mem x _ (mul_mem hq ho) fun h ↦ hq' ?_
    have : q⁻¹ = o * (q * o)⁻¹ := by field_simp
    rw [this]
    exact mul_mem ho h

omit hO in
private theorem one_add_ne_zero {x : X} {q : K} (hq' : q⁻¹ ∉ O x) : 1 + q ≠ 0 := by
  intro h
  have : q = -1 := by linear_combination h
  apply hq'
  rw [this, inv_neg, inv_one]
  exact neg_mem (one_mem _)

omit hO in
private theorem aeval_mem {x : X} {z : K} (hz : z ∈ O x) (p : k[X]) : aeval z p ∈ O x := by
  have h := aeval_algHom_apply (O x).val ⟨z, hz⟩ p
  rw [Subalgebra.coe_val] at h
  rw [h]
  exact Subtype.property _

omit hO in
private theorem aeval_eq_pow_mul_aeval_inv {t : K} (ht : t ≠ 0) {N : ℕ} {p : k[X]}
    (hp : p.natDegree ≤ N) : aeval t p = t ^ N * aeval t⁻¹ (p.reflect N) := by
  let := invertibleOfNonzero ht
  have h := eval₂_reflect_mul_pow (algebraMap k K) t N p hp
  rw [invOf_eq_inv] at h
  rw [aeval_def, aeval_def, ← h, mul_comm]

/-- The value of a nonzero polynomial `p` at an element `t` with `t ∉ O x` and `t⁻¹ ∈ O x` is
`t ^ deg p` times a unit of `O x`. -/
private theorem aeval_eq_mul {x : X} {t : K} (ht : t⁻¹ ∈ O x) (ht' : t ∉ O x) {p : k[X]}
    (hp : p ≠ 0) : ∃ w ∈ O x, w⁻¹ ∈ O x ∧ w ≠ 0 ∧ aeval t p = t ^ p.natDegree * w := by
  have ht0 : t ≠ 0 := by rintro rfl; exact ht' (zero_mem _)
  have hlc : algebraMap k K p.leadingCoeff ≠ 0 := by simpa using hp
  set z := t⁻¹ with hz
  set o := algebraMap k K p.leadingCoeff⁻¹ * aeval z p.reverse.divX with ho
  have hoO : o ∈ O x := mul_mem (algebraMap_mem _ _) (aeval_mem ht _)
  have hzt : z⁻¹ ∉ O x := by rwa [hz, inv_inv]
  have hw : aeval z p.reverse = algebraMap k K p.leadingCoeff * (1 + z * o) := by
    conv_lhs => rw [← p.reverse.divX_mul_X_add]
    simp only [map_add, map_mul, aeval_X, aeval_C, coeff_zero_reverse, ho, map_inv₀]
    field_simp
    ring
  have h1 : 1 + z * o ≠ 0 := by
    by_cases h0 : o = 0
    · simp [h0]
    · refine one_add_ne_zero (O := O) (x := x) fun h ↦ hzt ?_
      have : z⁻¹ = o * (z * o)⁻¹ := by
        have : z ≠ 0 := inv_ne_zero ht0
        field_simp
      rw [this]
      exact mul_mem hoO h
  refine ⟨aeval z p.reverse, aeval_mem ht _, ?_, ?_, ?_⟩
  · rw [hw, mul_inv, ← map_inv₀]
    exact mul_mem (algebraMap_mem _ _) (hO.inv_one_add_mul_mem ht hzt hoO)
  · rw [hw]
    exact mul_ne_zero hlc h1
  · exact aeval_eq_pow_mul_aeval_inv ht0 le_rfl

/-- A polynomial of positive degree in an element `t` with `t ∉ O x` and `t⁻¹ ∈ O x` has the same
two properties. -/
private theorem inv_aeval_mem {x : X} {t : K} (ht : t⁻¹ ∈ O x) (ht' : t ∉ O x) {p : k[X]}
    (hp : 0 < p.natDegree) : (aeval t p)⁻¹ ∈ O x ∧ aeval t p ∉ O x := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have ht0 : t ≠ 0 := by rintro rfl; exact ht' (zero_mem _)
  obtain ⟨w, hw, hw', hw0, h⟩ := hO.aeval_eq_mul ht ht' hp0
  constructor
  · rw [h, mul_inv, ← inv_pow]
    exact mul_mem (pow_mem ht _) hw'
  · intro hmem
    apply ht'
    have : t = aeval t p * w⁻¹ * t⁻¹ ^ (p.natDegree - 1) := by
      rw [h]
      obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n + 1 := ⟨p.natDegree - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel, inv_pow, pow_succ]
      field_simp
    rw [this]
    exact mul_mem (mul_mem hmem hw') (pow_mem ht _)

omit hO in
private theorem inv_pow_notMem {x : X} {q : K} (hq : q ∈ O x) (hq' : q⁻¹ ∉ O x) {n : ℕ}
    (hn : n ≠ 0) : (q ^ n)⁻¹ ∉ O x := by
  intro h
  apply hq'
  have hq0 : q ≠ 0 := by rintro rfl; exact hq' (by simp)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have : q⁻¹ = q ^ m * (q ^ (m + 1))⁻¹ := by
    rw [pow_succ]
    field_simp
  rw [this]
  exact mul_mem (pow_mem hq _) h

end IsLocalFamily

/-- A chart of a family `O` of `k`-subalgebras of a field `K`: a set `U` of indices with finite
complement and an element `t` of `K` such that

* `t` lies in `O x` for `x ∈ U`, while for `x ∉ U` it does not and `t⁻¹` does;
* for every family `α` of elements of `K` with `α x ∈ O x` for almost all `x`, there is `g` in `K`
  with `α x - g ∈ O x` for all `x ∈ U`;
* there are finitely many elements of `K`, lying in `O x` for all `x ∈ U`, such that every `g` in
  `K` has a multiple `p(t) g`, with `p` a nonzero polynomial over `k`, that is a combination of them
  with coefficients polynomials in `t`;
* for every `x ∈ U` with `O x ≠ K`, there is a polynomial `p` over `k` of positive degree such that
  `p(t)` is not zero and is not invertible in `O x`. -/
structure IsChart (O : X → Subalgebra k K) (U : Set X) (t : K) : Prop where
  finite_compl : Uᶜ.Finite
  param_mem : ∀ x ∈ U, t ∈ O x
  inv_param_mem : ∀ x ∉ U, t⁻¹ ∈ O x ∧ t ∉ O x
  approx : ∀ α : X → K, {x | α x ∉ O x}.Finite → ∃ g : K, ∀ x ∈ U, α x - g ∈ O x
  exists_finset : ∃ s : Finset K, (∀ e ∈ s, ∀ x ∈ U, e ∈ O x) ∧
    ∀ g : K, ∃ p : k[X], p ≠ 0 ∧ ∃ c : K → k[X], aeval t p * g = ∑ e ∈ s, aeval t (c e) * e
  exists_poly : ∀ x ∈ U, O x ≠ ⊤ →
    ∃ p : k[X], 0 < p.natDegree ∧ (aeval t p)⁻¹ ∉ O x

/-- Weak approximation: elements of `K` prescribed at finitely many indices differ from a single
element of `K` by elements of the `O x`. -/
private theorem IsLocalFamily.exists_forall_sub_mem (hO : IsLocalFamily O)
    (hchart : ∀ x, O x ≠ ⊤ → ∃ U t, x ∈ U ∧ IsChart O U t) (S : Finset X) (α : X → K) :
    ∃ g : K, ∀ x ∈ S, α x - g ∈ O x := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  by_cases htop : ∀ x ∈ S, O x = ⊤
  · exact ⟨0, fun x hx ↦ by rw [htop x hx]; exact Algebra.mem_top⟩
  push Not at htop
  obtain ⟨y, hyS, hy⟩ := htop
  obtain ⟨U, t, hyU, hU⟩ := hchart y hy
  obtain ⟨g₂, hg₂⟩ := hU.approx (fun x ↦ if x ∈ S then α x else 0) (S.finite_toSet.subset
    fun x hx ↦ by
    by_contra h
    simp only [Finset.mem_coe] at h
    simp [h] at hx)
  obtain ⟨g₁, hg₁⟩ := ih (S.filter (· ∉ U)).card (by
    rw [← hn]
    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨y, hyS, by simpa using hyU⟩)) _ rfl
  set h := g₂ - g₁ with hh
  let T := S.filter fun x ↦ x ∈ U ∧ O x ≠ ⊤
  have hT : ∀ x ∈ T, ∃ p : k[X], 0 < p.natDegree ∧ (aeval t p)⁻¹ ∉ O x := fun x hx ↦ by
    simp only [T, Finset.mem_filter] at hx
    exact hU.exists_poly x hx.2.1 hx.2.2
  choose! p hp hp' using hT
  have hyT : y ∈ T := by simp [T, hyS, hyU, hy]
  set P := ∏ x ∈ T, p x with hP
  set q := aeval t P with hq
  have hpne : ∀ x ∈ T, aeval t (p x) ≠ 0 := fun x hx h0 ↦ hp' x hx (by simp [h0])
  have hPdeg : 0 < P.natDegree := by
    rw [hP, natDegree_prod _ _ fun x hx h0 ↦ by simpa [h0] using hp x hx]
    exact (hp y hyT).trans_le (Finset.single_le_sum (f := fun x ↦ (p x).natDegree)
      (fun _ _ ↦ Nat.zero_le _) hyT)
  have hq₂ : ∀ x ∈ T, q ∈ O x ∧ q⁻¹ ∉ O x := by
    intro x hx
    have hxU : x ∈ U := by simp only [T, Finset.mem_filter] at hx; exact hx.2.1
    refine ⟨aeval_mem (hU.param_mem x hxU) _, fun h' ↦ hp' x hx ?_⟩
    have : (aeval t (p x))⁻¹ = q⁻¹ * aeval t (∏ x' ∈ T.erase x, p x') := by
      have h1 : q = aeval t (p x) * aeval t (∏ x' ∈ T.erase x, p x') := by
        rw [hq, hP, ← Finset.mul_prod_erase T p hx, map_mul]
      have h2 : aeval t (∏ x' ∈ T.erase x, p x') ≠ 0 := by
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun x' hx' ↦ hpne x' (Finset.mem_of_mem_erase hx')
      rw [h1]
      field_simp
    rw [this]
    exact mul_mem h' (aeval_mem (hU.param_mem x hxU) _)
  have hq₁ : ∀ x, x ∉ U → q⁻¹ ∈ O x ∧ q ∉ O x := fun x hx ↦
    hO.inv_aeval_mem (hU.inv_param_mem x hx).1 (hU.inv_param_mem x hx).2 hPdeg
  choose! N hN using fun x (hx : x ∈ T) ↦
    hO.exists_pow_mul_mem x q (hq₂ x hx).1 (hq₂ x hx).2 h
  choose! M hM using fun x (hx : x ∉ U) ↦
    hO.exists_pow_mul_mem x q⁻¹ (hq₁ x hx).1 (by rw [inv_inv]; exact (hq₁ x hx).2) h
  set n₀ := T.sup N + (S.filter (· ∉ U)).sup M + 1 with hn₀
  refine ⟨g₁ + (1 + q ^ n₀)⁻¹ * h, fun x hx ↦ ?_⟩
  by_cases hxU : x ∈ U
  · by_cases hxt : O x = ⊤
    · rw [hxt]; exact Algebra.mem_top
    have hxT : x ∈ T := by simp [T, hx, hxU, hxt]
    have hle : N x ≤ n₀ := (Finset.le_sup (f := N) hxT).trans (by omega)
    have h1 : 1 + q ^ n₀ ≠ 0 :=
      one_add_ne_zero (inv_pow_notMem (hq₂ x hxT).1 (hq₂ x hxT).2 (by omega))
    have h2 : α x - (g₁ + (1 + q ^ n₀)⁻¹ * h) =
        (α x - g₂) + q ^ n₀ * h * (1 + q ^ n₀)⁻¹ := by
      rw [hh]
      field_simp
      ring
    rw [h2]
    have h3 := hg₂ x hxU
    rw [ite_eq_left hx] at h3
    exact add_mem h3 (mul_mem (hN x hxT _ hle) (hO.inv_one_add_mem x _ (pow_mem (hq₂ x hxT).1 _)
      (inv_pow_notMem (hq₂ x hxT).1 (hq₂ x hxT).2 (by omega))))
  · have hxS : x ∈ S.filter (· ∉ U) := by simp [hx, hxU]
    have hle : M x ≤ n₀ := (Finset.le_sup (f := M) hxS).trans (by omega)
    have hq' : (q⁻¹)⁻¹ ∉ O x := by rw [inv_inv]; exact (hq₁ x hxU).2
    have h1 : 1 + q⁻¹ ^ n₀ ≠ 0 :=
      one_add_ne_zero (inv_pow_notMem (hq₁ x hxU).1 hq' (by omega))
    have hq0 : q ≠ 0 := fun h0 ↦ (hq₁ x hxU).2 (by rw [h0]; exact zero_mem _)
    have h2 : α x - (g₁ + (1 + q ^ n₀)⁻¹ * h) =
        (α x - g₁) - q⁻¹ ^ n₀ * h * (1 + q⁻¹ ^ n₀)⁻¹ := by
      have h4 : 1 + q ^ n₀ = q ^ n₀ * (1 + q⁻¹ ^ n₀) := by
        rw [mul_add, mul_one, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, add_comm]
      rw [h4, mul_inv, inv_pow]
      ring
    rw [h2]
    exact sub_mem (hg₁ x hxS) (mul_mem (hM x hxU _ hle) (hO.inv_one_add_mem x _
      (pow_mem (hq₁ x hxU).1 _) (inv_pow_notMem (hq₁ x hxU).1 hq' (by omega))))

namespace IsLocalFamily

variable (hO : IsLocalFamily O)
include hO

/-- If `t ∉ O x`, `t⁻¹ ∈ O x` and `deg r ≤ deg p`, then `r(t) / p(t)` lies in `O x`. -/
private theorem aeval_div_aeval_mem {x : X} {t : K} (ht : t⁻¹ ∈ O x) (ht' : t ∉ O x) {r p : k[X]}
    (hp : p ≠ 0) (hr : r.natDegree ≤ p.natDegree) : aeval t r / aeval t p ∈ O x := by
  have ht0 : t ≠ 0 := by rintro rfl; exact ht' (zero_mem _)
  obtain ⟨w, hw, hw', hw0, h⟩ := hO.aeval_eq_mul ht ht' hp
  rw [h, aeval_eq_pow_mul_aeval_inv ht0 hr, mul_div_mul_left _ _ (pow_ne_zero _ ht0),
    div_eq_mul_inv]
  exact mul_mem (aeval_mem ht _) hw'

omit hO in
/-- The expansion of `r(t) / p(t)`, for `deg r ≤ deg p`, in powers of `t⁻¹` up to order `N`. -/
private theorem exists_expansion {t : K} (ht0 : t ≠ 0) {p : k[X]} (hp : aeval t p ≠ 0)
    (N : ℕ) : ∀ r : k[X], r.natDegree ≤ p.natDegree → ∃ c ∈ degreeLT k N, ∃ r' : k[X],
      r'.natDegree ≤ p.natDegree ∧
        aeval t r / aeval t p = aeval t⁻¹ c + t⁻¹ ^ N * (aeval t r' / aeval t p) := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  induction N with
  | zero => exact fun r hr ↦ ⟨0, zero_mem _, r, hr, by simp⟩
  | succ N ih =>
    intro r hr
    set c₀ := r.coeff p.natDegree / p.leadingCoeff with hc₀
    set r₁ := r - C c₀ * p with hr₁
    have hdeg : (X * r₁).natDegree ≤ p.natDegree := by
      by_cases h0 : r₁ = 0
      · simp [h0]
      rw [natDegree_X_mul h0]
      have h1 : r₁.natDegree ≤ p.natDegree :=
        (natDegree_sub_le _ _).trans (max_le hr (natDegree_C_mul_le _ _))
      have h2 : r₁.coeff p.natDegree = 0 := by
        have : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
        rw [hr₁, coeff_sub, coeff_C_mul, coeff_natDegree, hc₀, div_mul_cancel₀ _ this, sub_self]
      rcases h1.lt_or_eq with h3 | h3
      · omega
      · rw [← h3, coeff_natDegree, leadingCoeff_eq_zero] at h2
        exact absurd h2 h0
    obtain ⟨c, hc, r', hr', h⟩ := ih _ hdeg
    refine ⟨C c₀ + X * c, ?_, r', hr', ?_⟩
    · refine add_mem ?_ ?_
      · rw [mem_degreeLT]
        exact degree_C_le.trans_lt (by exact_mod_cast N.succ_pos)
      · rw [mem_degreeLT] at hc ⊢
        rw [degree_mul, degree_X]
        by_cases h0 : c = 0
        · simp [h0]
        · rw [degree_eq_natDegree h0] at hc ⊢
          have : c.natDegree < N := by exact_mod_cast hc
          exact_mod_cast (by omega : 1 + c.natDegree < N + 1)
    · have h1 : aeval t r / aeval t p =
          algebraMap k K c₀ + t⁻¹ * (aeval t (X * r₁) / aeval t p) := by
        rw [hr₁]
        simp only [map_mul, map_sub, aeval_X, aeval_C]
        field_simp
        ring
      rw [h1, h]
      simp only [map_add, map_mul, aeval_X, aeval_C]
      ring

/-- For a chart `U`, every element of `K` is the sum of an element lying in `O x` for `x ∈ U`, an
element of a fixed finite-dimensional space and an element lying in `O x` for `x ∉ U`. -/
private theorem exists_decomposition {U : Set X} {t : K} (hU : IsChart O U t) :
    ∃ (s : Finset K) (N : ℕ), ∀ g : K, ∃ (c : s → degreeLT k N) (a : K),
      (∀ x ∈ U, a ∈ O x) ∧ ∀ x ∉ U, g - a - ∑ e, aeval t⁻¹ (c e : k[X]) * (e : K) ∈ O x := by
  classical
  obtain ⟨s, hs, hsg⟩ := hU.exists_finset
  by_cases hne : ∀ x, x ∈ U
  · -- the chart is everything
    exact ⟨∅, 0, fun g ↦ ⟨fun _ ↦ 0, 0, fun x _ ↦ zero_mem _, fun x hx ↦ absurd (hne x) hx⟩⟩
  push Not at hne
  obtain ⟨x₀, hx₀⟩ := hne
  have ht0 : t ≠ 0 := by rintro rfl; exact (hU.inv_param_mem x₀ hx₀).2 (zero_mem _)
  -- a uniform exponent
  have hN : ∃ N, ∀ x ∉ U, ∀ e ∈ s, t⁻¹ ^ N * e ∈ O x := by
    choose! M hM using fun (x : X) (hx : x ∉ U) (e : K) ↦
      hO.exists_pow_mul_mem x t⁻¹ (hU.inv_param_mem x hx).1
        (by rw [inv_inv]; exact (hU.inv_param_mem x hx).2) e
    refine ⟨hU.finite_compl.toFinset.sup fun x ↦ s.sup (M x), fun x hx e he ↦ hM x hx e _ ?_⟩
    exact (Finset.le_sup (f := M x) he).trans
      (Finset.le_sup (f := fun x ↦ s.sup (M x)) (by simpa using hx))
  obtain ⟨N, hN⟩ := hN
  refine ⟨s, N, fun g ↦ ?_⟩
  obtain ⟨p, hp, c, hc⟩ := hsg g
  have hpt : aeval t p ≠ 0 := by
    obtain ⟨w, -, -, hw0, h⟩ := hO.aeval_eq_mul (hU.inv_param_mem x₀ hx₀).1
      (hU.inv_param_mem x₀ hx₀).2 hp
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ ht0) hw0
  have hdiv : ∀ e, (c e % p).natDegree ≤ p.natDegree := fun e ↦
    natDegree_le_natDegree (degree_mod_lt _ hp).le
  choose d hd r' hr' h using fun e ↦ exists_expansion ht0 hpt N (c e % p) (hdiv e)
  refine ⟨fun e ↦ ⟨d e, hd e⟩, ∑ e ∈ s, aeval t (c e / p) * e, fun x hx ↦
    sum_mem fun e he ↦ mul_mem (aeval_mem (hU.param_mem x hx) _) (hs e he x hx), fun x hx ↦ ?_⟩
  have hg : g - ∑ e ∈ s, aeval t (c e / p) * e - ∑ e : s, aeval t⁻¹ (d e) * (e : K) =
      ∑ e ∈ s, (aeval t (r' e) / aeval t p) * (t⁻¹ ^ N * e) := by
    rw [Finset.sum_coe_sort s fun e ↦ aeval t⁻¹ (d e) * e, sub_sub, ← Finset.sum_add_distrib,
      sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
    have h1 : g = ∑ e ∈ s, aeval t (c e) * e / aeval t p := by
      rw [← Finset.sum_div, ← hc]
      field_simp
    rw [h1]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h2 : aeval t (c e) = aeval t p * aeval t (c e / p) + aeval t (c e % p) := by
      rw [← map_mul, ← map_add, EuclideanDomain.div_add_mod]
    have h3 : aeval t (c e) / aeval t p = aeval t (c e / p) +
        (aeval t⁻¹ (d e) + t⁻¹ ^ N * (aeval t (r' e) / aeval t p)) := by
      rw [h2, add_div, mul_div_cancel_left₀ _ hpt, h e]
    rw [mul_div_right_comm, h3]
    ring
  rw [hg]
  exact sum_mem fun e he ↦ mul_mem (hO.aeval_div_aeval_mem (hU.inv_param_mem x hx).1
    (hU.inv_param_mem x hx).2 hp (hr' e)) (hN x hx e he)

/-- Let `O` be a family of `k`-subalgebras of a field `K` such that every element of `K` lies in
almost all of them. If `O` is a local family and every index `x` with `O x ≠ K` lies in a chart,
then the adeles of `O` modulo the constant adeles and the families of elements of the `O x` form a
finite-dimensional space over `k`. -/
theorem finiteDimensional_coker (h : ∀ g : K, {x | g ∉ O x}.Finite)
    (hchart : ∀ x, O x ≠ ⊤ → ∃ U t, x ∈ U ∧ IsChart O U t) :
    FiniteDimensional k ((adeles O ⧸ LinearMap.range (constants h).toLinearMap) ⧸
      LinearMap.range (adelicMap h 1)) := by
  classical
  by_cases htop : ∀ x, O x = ⊤
  · have hsurj : Function.Surjective (adelicMap h 1) := by
      intro y
      obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ y
      refine ⟨fun x ↦ ⟨α.1 x, htop x ▸ Algebra.mem_top⟩, ?_⟩
      change Submodule.mkQ _ (1 * integralAdele _) = _
      rw [one_mul]
      rfl
    have := Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hsurj)
    exact Module.Finite.of_surjective (0 : k →ₗ[k] _) fun y ↦ ⟨0, Subsingleton.elim _ _⟩
  push Not at htop
  obtain ⟨y, hy⟩ := htop
  obtain ⟨U, t, -, hU⟩ := hchart y hy
  obtain ⟨s, N, hsN⟩ := hO.exists_decomposition hU
  let θ : (s → degreeLT k N) →ₗ[k] K := ∑ e : s,
    (LinearMap.mulRight k (e : K)) ∘ₗ (aeval t⁻¹).toLinearMap ∘ₗ (degreeLT k N).subtype ∘ₗ
      LinearMap.proj e
  have hθ : ∀ c, θ c = ∑ e, aeval t⁻¹ (c e : k[X]) * (e : K) := fun c ↦ by
    simp [θ, LinearMap.sum_apply]
  let ε : K →ₗ[k] adeles O :=
    { toFun := fun w ↦ ⟨fun x ↦ if x ∈ U then 0 else w, by
        rw [mem_adeles]
        refine hU.finite_compl.subset fun x hx hxU ↦ hx ?_
        simp [hxU]⟩
      map_add' := fun a b ↦ Subtype.ext (funext fun x ↦ by by_cases hx : x ∈ U <;> simp [hx])
      map_smul' := fun a b ↦ Subtype.ext (funext fun x ↦ by by_cases hx : x ∈ U <;> simp [hx]) }
  let q₁ := (LinearMap.range (constants h).toLinearMap).mkQ
  let q₂ := (LinearMap.range (adelicMap h 1)).mkQ
  have : Module.Finite k (degreeLT k N) := Module.Finite.equiv (degreeLTEquiv k N).symm
  refine Module.Finite.of_surjective (q₂ ∘ₗ q₁ ∘ₗ ε ∘ₗ θ) fun y ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨g₁, hg₁⟩ := hU.approx α.1 α.2
  obtain ⟨g₂, hg₂⟩ := hO.exists_forall_sub_mem hchart hU.finite_compl.toFinset fun x ↦ α.1 x - g₁
  obtain ⟨c, a, ha, hc⟩ := hsN g₂
  refine ⟨c, ?_⟩
  let o : ∀ x, O x := fun x ↦ ⟨α.1 x - (g₁ + a) - (ε (θ c)).1 x, by
    by_cases hx : x ∈ U
    · have : (ε (θ c)).1 x = 0 := by simp [ε, hx]
      rw [this, sub_zero, ← sub_sub]
      exact sub_mem (hg₁ x hx) (ha x hx)
    · have : (ε (θ c)).1 x = θ c := by simp [ε, hx]
      rw [this, hθ]
      have h1 := add_mem (hg₂ x (by simpa using hx)) (hc x hx)
      convert h1 using 1
      ring⟩
  have hα : α = constants h (g₁ + a) + ε (θ c) + integralAdele o := by
    refine Subtype.ext (funext fun x ↦ ?_)
    change α.1 x = (g₁ + a) + (ε (θ c)).1 x + (α.1 x - (g₁ + a) - (ε (θ c)).1 x)
    ring
  have h1 : q₁ (constants h (g₁ + a)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨g₁ + a, rfl⟩
  have h2 : q₂ (q₁ (integralAdele o)) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨o, ?_⟩
    simp [adelicMap, q₁]
  change q₂ (q₁ (ε (θ c))) = q₂ (q₁ α)
  conv_rhs => rw [hα]
  rw [map_add, map_add, map_add, map_add, h1, h2, map_zero, zero_add, add_zero]

end IsLocalFamily

end CurveAdeles
