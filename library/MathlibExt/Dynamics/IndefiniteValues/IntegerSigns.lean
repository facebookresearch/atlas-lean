/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.OmittedValues
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Integer columns of opposite sign with independent values

Fix an integer argument of positive value. If the values on integer columns all
belong to the rational span of its value, polarization and a common
denominator give an integral coefficient matrix up to scale. Otherwise
a rational-linear map separates two values. By translating far enough in
a negative direction we can take the second value to be negative.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

variable {n : ℕ}

/-- A real quadratic form in finitely many coordinates is continuous.
Use `Matrix.toBilin'_apply` on the associated bilinear form. -/
theorem continuous_form (Q : QuadraticForm ℝ (Fin n → ℝ)) : Continuous Q := by
  let A := LinearMap.BilinForm.toMatrix' Q.associated
  have he (x : Fin n → ℝ) : Q x = ∑ i, ∑ j, x i * A i j * x j := by
    unfold A
    rw [← Matrix.toBilin'_apply, Matrix.toBilin'_toMatrix',
      QuadraticMap.associated_eq_self_apply]
  rw [show (⇑Q) = _ from funext he]
  fun_prop

private theorem clear_matrix (Q : QuadraticForm ℝ (Fin n → ℝ)) (u : ℝ)
    (h : ∀ z : Fin n → ℤ, Q (fun i => (z i : ℝ)) ∈ Submodule.span ℚ {u}) :
    ∃ (c : ℝ) (A : Matrix (Fin n) (Fin n) ℤ),
      ∀ x, Q x = c * ∑ i, ∑ j, (A i j : ℝ) * x i * x j := by
  let W := Submodule.span ℚ ({u} : Set ℝ)
  have hv (i : Fin n) : (Pi.single i 1 : Fin n → ℝ) =
      fun j => ((Pi.single i 1 : Fin n → ℤ) j : ℝ) := by
    funext j
    simp [Pi.single_apply]
  have hw (i j : Fin n) :
      Q (Pi.single i 1 + Pi.single j 1) - Q (Pi.single i 1) - Q (Pi.single j 1) ∈ W := by
    apply W.sub_mem
    · apply W.sub_mem
      · rw [hv i, hv j]
        convert h (Pi.single i 1 + Pi.single j 1) using 2
        funext k
        simp
      · rw [hv]
        exact h _
    · rw [hv]
      exact h _
  have he (ij : Fin n × Fin n) := Submodule.mem_span_singleton.mp (hw ij.1 ij.2)
  choose r hr using he
  obtain ⟨⟨D, hD⟩, hclear⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) r
  simp only [IsLocalization.IsInteger, RingHom.mem_rangeS, Algebra.smul_def,
    algebraMap_int_eq, Int.coe_castRingHom] at hclear
  choose A hA using hclear
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hD
  have hcoeff (i j : Fin n) :
      Q.associated (Pi.single i 1) (Pi.single j 1) = u / (2 * D) * A (i,j) := by
    have h1 := hr (i,j)
    change (r (i,j) : ℚ) • u = Q (Pi.single i 1 + Pi.single j 1) -
      Q (Pi.single i 1) - Q (Pi.single j 1) at h1
    rw [Rat.smul_def] at h1
    have h2 : (A (i,j) : ℝ) = D * (r (i,j) : ℝ) := by exact_mod_cast hA (i,j)
    have hb (x y : Fin n → ℝ) : Q (x + y) - Q x - Q y = 2 * Q.associated x y := by
      rw [← QuadraticMap.associated_eq_self_apply ℝ Q (x + y)]
      simp only [map_add, LinearMap.add_apply, QuadraticMap.associated_eq_self_apply,
        QuadraticMap.associated_isSymm ℝ Q y x]
      unfold QuadraticMap.associated
      ring
    rw [hb] at h1
    rw [h2]
    field_simp
    linear_combination -h1
  refine ⟨u / (2 * D), Matrix.of (fun i j => A (i,j)), fun x => ?_⟩
  rw [← QuadraticMap.associated_eq_self_apply ℝ Q x,
    ← Matrix.toBilin'_toMatrix' Q.associated, Matrix.toBilin'_apply]
  simp only [Finset.mul_sum, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.BilinForm.toMatrix'_apply, hcoeff]
  ring

private theorem negative_detects (Q : QuadraticForm ℝ (Fin n → ℝ))
    (hn : ∃ v, Q v < 0) (L : ℝ →ₗ[ℚ] ℝ) (z : Fin n → ℤ)
    (hz : L (Q fun i => (z i : ℝ)) ≠ 0) :
    ∃ b : Fin n → ℤ, Q (fun i => (b i : ℝ)) < 0 ∧ L (Q fun i => (b i : ℝ)) ≠ 0 := by
  obtain ⟨v, hv⟩ := hn
  have hc := continuous_form Q
  obtain ⟨u, a, hu, ha⟩ := integer_direction
    ((isOpen_lt hc continuous_const).mem_nhds (show v ∈ {w | Q w < 0} from hv))
  let x (i : Fin n) := (a i : ℝ)
  let y (i : Fin n) := (z i : ℝ)
  change Q (u • x) < 0 at ha
  rw [Q.map_smul, smul_eq_mul] at ha
  have hx := neg_of_mul_neg_right ha (by positivity)
  by_contra! h
  have h0 : L (Q x) = 0 := h a hx
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have he (w : Fin n → ℝ) : ∀ᶠ m : ℕ in Filter.atTop, Q (((m : ℝ) + 1) • x + w) < 0 := by
    have hf : Continuous (fun t : ℝ => Q (x + t • w)) :=
      hc.comp (by fun_prop : Continuous fun t : ℝ => x + t • w)
    have hlt : Q (x + (0 : ℝ) • w) < 0 := by simpa using hx
    refine (((hf.tendsto 0).comp ht).eventually_lt_const hlt).mono fun m hm => ?_
    have hp : 0 < (m : ℝ) + 1 := by positivity
    have he : ((m : ℝ) + 1) • (x + (1 / ((m : ℝ) + 1)) • w) =
        ((m : ℝ) + 1) • x + w := by
      rw [smul_add, smul_smul, mul_one_div, div_self hp.ne', one_smul]
    rw [← he, Q.map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (by positivity) hm
  obtain ⟨m, hm, hm'⟩ := ((he y).and (he (-y))).exists
  let w := ((m : ℝ) + 1) • x
  have h1 : L (Q (w + y)) = 0 := by
    have he' : w + y = fun i => (((((m : ℤ) + 1) • a + z) i : ℤ) : ℝ) := by
      ext i
      simp [w, x, y]
    rw [he']
    exact h _ (he' ▸ hm)
  have h2 : L (Q (w - y)) = 0 := by
    have he' : w - y = fun i => (((((m : ℤ) + 1) • a - z) i : ℤ) : ℝ) := by
      ext i
      simp [w, x, y]
    rw [he']
    exact h _ (by rw [← he', sub_eq_add_neg]; exact hm')
  have hw : L (Q w) = 0 := by
    unfold w
    rw [Q.map_smul, smul_eq_mul]
    have he' : ((m : ℝ) + 1) * (m + 1) * Q x = ((m + 1) * (m + 1)) • Q x := by
      rw [nsmul_eq_mul]; push_cast; rfl
    rw [he', map_nsmul, h0, smul_zero]
  have hq : Q (w + y) + Q (w - y) = Q w + Q w + (Q y + Q y) := by
    simp only [← QuadraticMap.associated_eq_self_apply ℝ Q, map_add, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply]
    ring
  have hh := congrArg L hq
  simp only [map_add L, h1, h2, hw] at hh
  apply hz
  change L (Q y) = 0
  linarith

/-- For an indefinite real form not proportional to an integral coefficient
matrix, there are integer arguments `a,b` with positive and negative values
respectively, and a rational-linear functional killing the first value but
not the second. Use `IsLocalization.exist_integer_multiples_of_finite` to
clear denominators and `Submodule.exists_dual_map_eq_bot_of_notMem` for
rational separation. -/
theorem integer_signs (Q : QuadraticForm ℝ (Fin n → ℝ))
    (hindef : (∃ v, 0 < Q v) ∧ ∃ v, Q v < 0)
    (hirr : ¬ ∃ (c : ℝ) (A : Matrix (Fin n) (Fin n) ℤ),
      ∀ x, Q x = c * ∑ i, ∑ j, (A i j : ℝ) * x i * x j) :
    ∃ (a b : Fin n → ℤ) (L : ℝ →ₗ[ℚ] ℝ), 0 < Q (fun i => (a i : ℝ)) ∧
      Q (fun i => (b i : ℝ)) < 0 ∧ L (Q fun i => (a i : ℝ)) = 0 ∧
      L (Q fun i => (b i : ℝ)) ≠ 0 := by
  obtain ⟨⟨v, hv⟩, hn⟩ := hindef
  obtain ⟨u, a, hu, ha⟩ := integer_direction
    ((isOpen_lt continuous_const (continuous_form Q)).mem_nhds
      (show v ∈ {w | 0 < Q w} from hv))
  let x (i : Fin n) := (a i : ℝ)
  change 0 < Q (u • x) at ha
  rw [Q.map_smul, smul_eq_mul] at ha
  have hp := pos_of_mul_pos_right ha (by positivity)
  have h : ¬ ∀ z : Fin n → ℤ, Q (fun i => (z i : ℝ)) ∈ Submodule.span ℚ {Q x} :=
    fun he => hirr (clear_matrix Q (Q x) he)
  obtain ⟨z, hz⟩ := not_forall.mp h
  obtain ⟨L, hl, he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  have hL : L (Q x) = 0 := by
    have hm : L (Q x) ∈ (Submodule.span ℚ {Q x}).map L :=
      ⟨_, Submodule.subset_span (Set.mem_singleton _), rfl⟩
    rwa [he, Submodule.mem_bot] at hm
  let F := (Algebra.linearMap ℚ ℝ).comp L
  obtain ⟨b, hb, hLb⟩ := negative_detects Q hn F z (by
    change (L _ : ℝ) ≠ 0
    exact_mod_cast hl)
  refine ⟨a, b, F, hp, hb, ?_, hLb⟩
  change (L (Q x) : ℝ) = 0
  rw [hL, Rat.cast_zero]

end MathlibExt.Dynamics.IndefiniteValues
