/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion.Internal.ChordNumerator
import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion.Internal.ComplexSeries
import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion.Internal.DominantRoot
import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion.Internal.Specialization
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.ComputeDegree

/-!
# Singular expansion of the genus-filtered generating function of RNA structures

For `g, λ, r ≥ 1` with `λ ≤ r + 1` and `y` in a complex neighbourhood of `1`, the theorem
`singular_expansion` gives the behaviour of `𝐃_g(x, y)` at its dominant singularity `ρ(y)` and the
asymptotics of its coefficients in `x`, both uniformly in `y`.

Let `s = 𝐁 - 2(x²y)^r 𝐃_0`, whose square is the discriminant. Then `𝐃_g s^{6g-1}` is a polynomial
(`Internal.Specialization`), and near `y = 1` the discriminant has exactly one root `ρ(y)` in a
fixed disc, a simple one (`Internal.DominantRoot`). So `𝐃_g = H (1 - x / ρ(y))^{-(6g-1)/2}`, where
`H` converges in a larger disc, and `Internal.ComplexSeries` gives both expansions. The factor `H`
does not vanish at `ρ(y)`, because the numerator of the series of chord diagrams of genus `g` is
positive at `1/4` (`Internal.ChordNumerator`).

## References

* [T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*
  (Theorem 8, equations (10) and (11))][LiReidys2016Statistics].

The theorem is due to T. J. X. Li and C. M. Reidys (Theorem 8, equations (10) and (11)); it is
formalized here.
-/

open Finset Filter Topology MetaMathlibExt.HarerZagier
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
open scoped Polynomial PowerSeries

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.SingularExpansion.Internal

/-! ### Uniform bounds for polynomials in `x` and `y` -/

/-- A family of series bounded uniformly for `|y| ≤ 2`. -/
private def UniformBound (q : ℝ) (F : ℂ → ℂ⟦X⟧) : Prop :=
  ∃ (M : ℝ) (k : ℕ), 0 ≤ M ∧ ∀ y : ℂ, ‖y‖ ≤ 2 → CoeffBound (F y) M k q

private theorem UniformBound.mul {q : ℝ} (hq : 0 ≤ q) {F G : ℂ → ℂ⟦X⟧} (hF : UniformBound q F)
    (hG : UniformBound q G) : UniformBound q fun y => F y * G y := by
  obtain ⟨M, k, hM, h⟩ := hF
  obtain ⟨M', k', hM', h'⟩ := hG
  exact ⟨M * M', k + k' + 1, mul_nonneg hM hM', fun y hy => (h y hy).mul hq hM hM' (h' y hy)⟩

private theorem UniformBound.add {q : ℝ} (hq : 0 ≤ q) {F G : ℂ → ℂ⟦X⟧} (hF : UniformBound q F)
    (hG : UniformBound q G) : UniformBound q fun y => F y + G y := by
  obtain ⟨M, k, hM, h⟩ := hF
  obtain ⟨M', k', hM', h'⟩ := hG
  exact ⟨M + M', max k k', add_nonneg hM hM', fun y hy => (h y hy).add hq hM hM' (h' y hy)⟩

private theorem UniformBound.C {q : ℝ} (hq : 0 ≤ q) {c : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ y : ℂ, ‖y‖ ≤ 2 → ‖c y‖ ≤ M) : UniformBound q fun y => PowerSeries.C (c y) := by
  refine ⟨M, 0, hM, fun y hy n => ?_⟩
  rw [PowerSeries.coeff_C]
  split_ifs with h
  · subst h; simpa using hc y hy
  · rw [norm_zero]; positivity

private theorem UniformBound.X {q : ℝ} (hq : 0 < q) : UniformBound q fun _ => PowerSeries.X := by
  refine ⟨q⁻¹, 0, by positivity, fun y hy n => ?_⟩
  rw [PowerSeries.coeff_X]
  split_ifs with h
  · subst h; rw [pow_one, pow_zero, mul_one, inv_mul_cancel₀ hq.ne', norm_one]
  · rw [norm_zero]; positivity

private theorem UniformBound.one {q : ℝ} (hq : 0 ≤ q) : UniformBound q fun _ => 1 := by
  have := UniformBound.C hq (c := fun _ => 1) (M := 1) zero_le_one (fun _ _ => by simp)
  simpa using this

private theorem UniformBound.neg {q : ℝ} {F : ℂ → ℂ⟦X⟧} (hF : UniformBound q F) :
    UniformBound q fun y => -F y := by
  obtain ⟨M, k, hM, h⟩ := hF
  exact ⟨M, k, hM, fun y hy n => by rw [map_neg, norm_neg]; exact h y hy n⟩

private theorem UniformBound.pow {q : ℝ} (hq : 0 ≤ q) {F : ℂ → ℂ⟦X⟧} (hF : UniformBound q F)
    (m : ℕ) : UniformBound q fun y => F y ^ m := by
  induction m with
  | zero => simpa using UniformBound.one hq
  | succ m ih => simp only [pow_succ]; exact ih.mul hq hF

private theorem UniformBound.sum {q : ℝ} (hq : 0 ≤ q) {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ⟦X⟧}
    (h : ∀ i ∈ s, UniformBound q (F i)) : UniformBound q fun y => ∑ i ∈ s, F i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := UniformBound.C hq (c := fun _ => 0) (M := 0) le_rfl (fun _ _ => by simp)
    simpa using this
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add hq (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem uniformBound_arcMonomial {q : ℝ} (hq : 0 < q) :
    UniformBound q fun y => ((atY y arcMonomial : ℂ[X]) : ℂ⟦X⟧) := by
  have h := (UniformBound.C hq.le (c := fun y => y) (M := 2) (by norm_num) fun y hy => hy).mul hq.le
    ((UniformBound.X hq).pow hq.le 2)
  simpa [atY_arcMonomial] using h

private theorem uniformBound_polyA {q : ℝ} (hq : 0 < q) (r : ℕ) :
    UniformBound q fun y => ((atY y (polyA r) : ℂ[X]) : ℂ⟦X⟧) := by
  have h := ((UniformBound.one hq.le).add hq.le (uniformBound_arcMonomial hq).neg).add hq.le
    ((uniformBound_arcMonomial hq).pow hq.le r)
  simpa [atY_polyA, sub_eq_add_neg] using h

private theorem coe_sum_X_pow (m : ℕ) :
    ((∑ i ∈ range m, Polynomial.X ^ i : ℂ[X]) : ℂ⟦X⟧) = ∑ i ∈ range m, PowerSeries.X ^ i := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp

private theorem uniformBound_polyB {q : ℝ} (hq : 0 < q) (lam r : ℕ) :
    UniformBound q fun y => ((atY y (polyB lam r) : ℂ[X]) : ℂ⟦X⟧) := by
  have h := (((UniformBound.one hq.le).add hq.le (UniformBound.X hq).neg).mul hq.le
    (uniformBound_polyA hq r)).add hq.le (((uniformBound_arcMonomial hq).pow hq.le r).mul hq.le
      (UniformBound.sum hq.le (range (lam - 1)) fun i _ => (UniformBound.X hq).pow hq.le i))
  simpa [atY_polyB, sub_eq_add_neg, coe_sum_X_pow] using h

private theorem uniformBound_numerator {q : ℝ} (hq : 0 < q) (g lam r : ℕ) (Q : ℚ[X]) :
    UniformBound q fun y => ((atY y (numerator g lam r Q) : ℂ[X]) : ℂ⟦X⟧) := by
  have hA := uniformBound_polyA hq r
  have h := UniformBound.sum hq.le (range g) fun i _ =>
    (UniformBound.C hq.le (c := fun _ => ((Q.coeff i : ℚ) : ℂ)) (norm_nonneg _)
      fun _ _ => le_rfl).mul hq.le (((hA.mul hq.le ((((uniformBound_arcMonomial hq).pow hq.le r).mul
        hq.le hA).pow hq.le (2 * g + i))).mul hq.le ((uniformBound_polyB hq lam r).pow hq.le
          (6 * g - 2 - 2 * (2 * g + i)))))
  simpa only [coe_atY_numerator] using h

/-- The degree of the discriminant in `x` is bounded uniformly in `y`. -/
private theorem exists_natDegree_atY_discriminant_le (lam r : ℕ) :
    ∃ d, ∀ y, (atY y (discriminant lam r)).natDegree ≤ d := by
  have hm : ∀ y, (atY y arcMonomial).natDegree ≤ 2 := fun y => by
    rw [atY_arcMonomial]; compute_degree
  have hA : ∀ y, (atY y (polyA r)).natDegree ≤ 2 + r * 2 := fun y => by
    rw [atY_polyA]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((hm y).trans (by omega)))
    · exact (Polynomial.natDegree_pow_le_of_le r (hm y)).trans (by omega)
  have hS : (∑ i ∈ range (lam - 1), (Polynomial.X : ℂ[X]) ^ i).natDegree ≤ lam := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    rw [Polynomial.natDegree_X_pow]
    have := mem_range.mp hi; omega
  have hB : ∀ y, (atY y (polyB lam r)).natDegree ≤ (1 + (2 + r * 2)) + (r * 2 + lam) := fun y => by
    rw [atY_polyB]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (1 - Polynomial.X : ℂ[X]).natDegree ≤ 1 := by compute_degree
      have := hA y
      omega
    · refine Polynomial.natDegree_mul_le.trans ?_
      have := Polynomial.natDegree_pow_le_of_le r (hm y)
      omega
  refine ⟨2 * ((1 + (2 + r * 2)) + (r * 2 + lam)) + (r * 2 + (2 + r * 2)), fun y => ?_⟩
  rw [atY_discriminant]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_pow_le_of_le 2 (hB y)).trans (by omega)
  · refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (4 * atY y arcMonomial ^ r).natDegree ≤ r * 2 := by
      have h4 : (4 : ℂ[X]) = Polynomial.C 4 := (map_ofNat Polynomial.C 4).symm
      rw [h4]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le_of_le r (hm y))
    have := hA y
    omega

/-! ### The factorisation of `𝐃_g` for `y` near `1` -/

private theorem exists_regular_factor {g lam r : ℕ} (hg : 1 ≤ g) (hlam : 1 ≤ lam) (hr : 1 ≤ r)
    (hlr : lam ≤ r + 1) {Q : ℚ[X]} (hQd : Q.natDegree = g - 1) {s : ℚ⟦X⟧}
    (hs2 : s ^ 2 = 1 - PowerSeries.C 4 * PowerSeries.X) (hs0 : PowerSeries.constantCoeff s = 1)
    (hQ : chordSeries g * s ^ (6 * g - 1) = PowerSeries.X ^ (2 * g) * (Q : ℚ⟦X⟧)) {y ρ : ℂ} {R₁ : ℝ}
    {d : ℕ} (hR₁ : 0 < R₁) (h0 : (atY y (discriminant lam r)).eval ρ = 0)
    (h1 : (atY y (discriminant lam r)).derivative.eval ρ ≠ 0)
    (hroot : ∀ z, (atY y (discriminant lam r)).eval z = 0 → z = ρ ∨ R₁ ≤ ‖z‖)
    (hd : (atY y (discriminant lam r)).natDegree ≤ d) :
    ∃ p : ℂ⟦X⟧, CoeffBound p 1 d R₁⁻¹ ∧ (∃ E : ℂ[X], p ^ 2 * (E : ℂ⟦X⟧) = 1) ∧
      genFunAt g lam r y = ((atY y (numerator g lam r Q) : ℂ[X]) : ℂ⟦X⟧) * p ^ (6 * g - 1) *
        PowerSeries.rescale (-ρ⁻¹) (PowerSeries.binomialSeries ℂ
          (-(((6 * g - 1 : ℕ) : ℝ) * (1 / 2)))) := by
  have hρ : ρ ≠ 0 := by
    rintro rfl
    rw [eval_zero_atY_discriminant lam hr] at h0
    exact one_ne_zero h0
  obtain ⟨E, hfac, hdeg⟩ := exists_eq_one_sub_mul h0 hρ fun h => h1 (by simp [h])
  have hEρ : E.eval ρ ≠ 0 := by
    intro h
    apply h1
    rw [hfac, Polynomial.derivative_mul]
    simp [h, inv_mul_cancel₀ hρ]
  have hE0 : E.eval 0 = 1 := by
    have := eval_zero_atY_discriminant lam hr y
    rw [hfac, Polynomial.eval_mul] at this
    simpa using this
  have hEroot : ∀ z, E.eval z = 0 → R₁ ≤ ‖z‖ := by
    intro z hz
    refine (hroot z (by rw [hfac, Polynomial.eval_mul, hz, mul_zero])).resolve_left ?_
    rintro rfl
    exact hEρ hz
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_inv_sqrt hR₁ hE0 hEroot
  refine ⟨p, hp3.mono (by positivity) zero_le_one le_rfl (by omega), ⟨E, hp1⟩, ?_⟩
  set β := PowerSeries.rescale (-ρ⁻¹) (PowerSeries.binomialSeries ℂ (-(1 / 2) : ℝ)) with hβ
  have hs := rootAt_sq hlam hr y
  have hunit : rootAt lam r y * (p * β) = 1 := by
    refine eq_one_of_sq_eq_one ?_ ?_
    · have h2 := rescale_binomialSeries_neg_half_sq ρ⁻¹
      rw [← hβ] at h2
      rw [mul_pow, hs, hfac, Polynomial.coe_mul, mul_pow]
      linear_combination (β ^ 2 *
        ((1 - Polynomial.C ρ⁻¹ * Polynomial.X : ℂ[X]) : ℂ⟦X⟧)) * hp1 + h2
    · rw [map_mul, map_mul, constantCoeff_rootAt lam hr, hp2, hβ,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
      simp
  have hpow : PowerSeries.rescale (-ρ⁻¹) (PowerSeries.binomialSeries ℂ
      (-(((6 * g - 1 : ℕ) : ℝ) * (1 / 2)))) = β ^ (6 * g - 1) := by
    rw [hβ, ← map_pow, binomialSeries_pow, mul_neg]
  rw [hpow, ← genFunAt_mul_rootAt_pow hg hlam hr hlr hQd hs2 hs0 hQ]
  have h3 : rootAt lam r y ^ (6 * g - 1) * (p ^ (6 * g - 1) * β ^ (6 * g - 1)) = 1 := by
    rw [← mul_pow, ← mul_pow, hunit, one_pow]
  linear_combination (-genFunAt g lam r y) * h3

/-- The numerator does not vanish at a root of the discriminant at which `𝐁` does not vanish. -/
private theorem eval_numerator_ne_zero {g lam r : ℕ} (hg : 1 ≤ g) {Q : ℚ[X]}
    (hQd : Q.natDegree = g - 1) (hQ : 0 < Q.eval (1 / 4)) {y x : ℂ}
    (h0 : (atY y (discriminant lam r)).eval x = 0) (hB : (atY y (polyB lam r)).eval x ≠ 0) :
    (atY y (numerator g lam r Q)).eval x ≠ 0 := by
  set A := (atY y (polyA r)).eval x with hA
  set B := (atY y (polyB lam r)).eval x with hBdef
  set t := (atY y arcMonomial).eval x ^ r with ht
  have hD : B ^ 2 = 4 * (t * A) := by
    have h := h0
    simp only [atY_discriminant, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat] at h
    linear_combination h
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, mul_zero, mul_zero] at hD
    exact hB (pow_eq_zero_iff (two_ne_zero)|>.mp hD)
  have hval : (atY y (numerator g lam r Q)).eval x =
      ∑ i ∈ range g, ((Q.coeff i : ℚ) : ℂ) * (A * (t * A) ^ (2 * g + i) *
        B ^ (6 * g - 2 - 2 * (2 * g + i))) := by
    rw [numerator, map_sum, Polynomial.eval_finsetSum]
    simp only [map_mul, map_pow, atY_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      ← hA, ← hBdef, ← ht]
  have hQ4 : (Q.map (algebraMap ℚ ℂ)).eval (1 / 4) ≠ 0 := by
    rw [show (1 / 4 : ℂ) = algebraMap ℚ ℂ (1 / 4) by norm_num, Polynomial.eval_map_apply]
    simpa using hQ.ne'
  have hsum : (∑ i ∈ range g, ((Q.coeff i : ℚ) : ℂ) * (A * (t * A) ^ (2 * g + i) *
      B ^ (6 * g - 2 - 2 * (2 * g + i)))) =
        A * B ^ (6 * g - 2) * (1 / 4) ^ (2 * g) * (Q.map (algebraMap ℚ ℂ)).eval (1 / 4) := by
    rw [Polynomial.eval_eq_sum_range' (n := g) (by rw [Polynomial.natDegree_map]; omega), mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [Polynomial.coeff_map, show t * A = B ^ 2 * (1 / 4) by rw [hD]; ring, mul_pow, ← pow_mul,
      show 6 * g - 2 = 2 * (2 * g + i) + (6 * g - 2 - 2 * (2 * g + i)) by omega, pow_add B,
      Nat.add_sub_cancel_left, pow_add (1 / 4 : ℂ)]
    simp only [eq_ratCast]
    ring
  rw [hval, hsum]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA0 (pow_ne_zero _ hB))
    (pow_ne_zero _ (by norm_num))) hQ4

/-! ### Real arguments -/

private theorem aeval_discriminant_real (lam r : ℕ) (x y : ℝ) :
    ((MvPolynomial.aeval ![x, y] (discriminant lam r) : ℝ) : ℂ) =
      (atY y (discriminant lam r)).eval (x : ℂ) := by
  rw [eval_atY]
  simp [discriminant, polyB, polyA, arcMonomial]

private theorem eval_atY_discriminant_conj (lam r : ℕ) (y : ℝ) (z : ℂ) :
    (atY y (discriminant lam r)).eval ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) ((atY y (discriminant lam r)).eval z) := by
  simp [atY_discriminant, atY_polyB, atY_polyA, atY_arcMonomial, Polynomial.eval_finsetSum,
    Complex.conj_ofNat]

private theorem eq_rho {lam r : ℕ} {y : ℝ} {ρ : ℂ} {R₁ : ℝ}
    (h0 : (atY y (discriminant lam r)).eval ρ = 0) (hre : 0 < ρ.re) (hlt : ‖ρ‖ < R₁)
    (hroot : ∀ z, (atY y (discriminant lam r)).eval z = 0 → z = ρ ∨ R₁ ≤ ‖z‖) :
    ρ = (rho lam r y : ℂ) := by
  have h1 : (starRingEnd ℂ) ρ = ρ := by
    refine (hroot _ (by rw [eval_atY_discriminant_conj, h0, map_zero])).resolve_right fun h => ?_
    rw [Complex.norm_conj] at h
    linarith
  have h2 : ρ = (ρ.re : ℂ) := (Complex.conj_eq_iff_re.mp h1).symm
  have h3 : rho lam r y = ρ.re := by
    refine IsLeast.csInf_eq ⟨⟨hre, ?_⟩, fun x hx => ?_⟩
    · have h4 : ((MvPolynomial.aeval ![ρ.re, y] (discriminant lam r) : ℝ) : ℂ) = 0 := by
        rw [aeval_discriminant_real, ← h2, h0]
      exact_mod_cast h4
    · have h4 : (atY y (discriminant lam r)).eval (x : ℂ) = 0 := by
        rw [← aeval_discriminant_real, hx.2, Complex.ofReal_zero]
      rcases hroot _ h4 with h5 | h5
      · rw [← h5, Complex.ofReal_re]
      · rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le] at h5
        have := (Complex.re_le_norm ρ).trans hlt.le
        linarith
  rw [h3]; exact h2

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.SingularExpansion.Internal

namespace WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures.SingularExpansion.Internal

/-- **Singular expansion of `𝐃_g`** (Li–Reidys 2016, Theorem 8, equations (10) and (11)): let
`g ≥ 1`, `λ ≥ 1`, `r ≥ 1` and `λ ≤ r + 1`. There are a neighbourhood `U` of `1` in `ℂ` and
functions `ρ`, `δ_g` and `c_g` from `ℂ` to `ℂ` such that:

* for every `y ∈ U`, `x = ρ(y)` solves `𝐁(x, y)² - 4(x²y)^r 𝐀(x, y) = 0`, and for real `y ∈ U`
  it is the least positive real solution `rho λ r y`;
* `δ_g` is analytic at `1` with `δ_g(1) ≠ 0`, and
  `𝐃_g(x, y) = δ_g(y) (ρ(y) - x)^{-(6g-1)/2} (1 + o(1))` as `x → ρ(y)` in the disc
  `|x| < |ρ(y)|`, uniformly for `y ∈ U`: for every `ε > 0` there is `η > 0` such that
  `|𝐃_g(x, y) (ρ(y) - x)^{(6g-1)/2} - δ_g(y)| ≤ ε |δ_g(y)|` (principal complex power) whenever
  `y ∈ U`, `|x| < |ρ(y)|` and `|x - ρ(y)| < η`;
* `c_g` is continuous and nonzero on `U`, and
  `[xⁿ] 𝐃_g(x, y) = c_g(y) n^{(6g-3)/2} ρ(y)^{-n} (1 + O(n⁻¹))` uniformly for `y ∈ U`: there
  are `K` and `N` such that, for `y ∈ U` and `n ≥ N`, the difference between `[xⁿ] 𝐃_g(x, y)`
  and `c_g(y) n^{(6g-3)/2} ρ(y)^{-n}` has absolute value at most `K / n` times that of the
  latter.

Here `𝐃_g(x, y)` is `genFunValue g λ r x y` and `[xⁿ] 𝐃_g(x, y)` is `coeffAt g λ r n y`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 8, equations (10) and (11). -/
public theorem singular_expansion {g lam r : ℕ} (hg : 1 ≤ g) (hlam : 1 ≤ lam)
    (hr : 1 ≤ r) (hlr : lam ≤ r + 1) :
    ∃ U ∈ 𝓝 (1 : ℂ), ∃ ρ δ c : ℂ → ℂ,
      (∀ y ∈ U, MvPolynomial.aeval ![ρ y, y] (discriminant lam r) = 0) ∧
      (∀ y : ℝ, (y : ℂ) ∈ U → ρ y = (rho lam r y : ℂ)) ∧
      AnalyticAt ℂ δ 1 ∧ δ 1 ≠ 0 ∧
      (∀ ε > 0, ∃ η > 0, ∀ y ∈ U, ∀ x : ℂ, ‖x‖ < ‖ρ y‖ → ‖x - ρ y‖ < η →
        ‖genFunValue g lam r x y * (ρ y - x) ^ ((6 * (g : ℂ) - 1) / 2) - δ y‖ ≤ ε * ‖δ y‖) ∧
      ContinuousOn c U ∧ (∀ y ∈ U, c y ≠ 0) ∧
      ∃ K : ℝ, ∃ N : ℕ, ∀ y ∈ U, ∀ n ≥ N,
        ‖coeffAt g lam r n y - c y * (((n : ℝ) ^ ((6 * (g : ℝ) - 3) / 2) : ℝ) : ℂ) * (ρ y)⁻¹ ^ n‖ ≤
          K * ‖c y * (((n : ℝ) ^ ((6 * (g : ℝ) - 3) / 2) : ℝ) : ℂ) * (ρ y)⁻¹ ^ n‖ / n := by
  obtain ⟨Q, s, hQd, hQ4, hs2, hs0, hQ⟩ := exists_chord_numerator hg
  obtain ⟨U, ρ, R₀, R₁, hUo, hU1, hR₀, hR₀₁, hρd, hρR, hρre, hU2, hroot, hsimple, hdom, hB⟩ :=
    exists_root_family hlam hr
  obtain ⟨d, hd⟩ := exists_natDegree_atY_discriminant_le lam r
  have hR₁ : 0 < R₁ := hR₀.trans hR₀₁
  have hq : 0 < R₁⁻¹ := inv_pos.mpr hR₁
  obtain ⟨M, k, hM, hNY⟩ := uniformBound_numerator hq g lam r Q
  -- the regular factor
  have hfac := fun y (hy : y ∈ U) => exists_regular_factor hg hlam hr hlr hQd hs2 hs0 hQ hR₁
    (hroot y hy) (hsimple y hy) (hdom y hy) (hd y)
  choose! p hp using hfac
  set m := 6 * g - 1 with hm
  set a : ℝ := (m : ℝ) * (1 / 2) with ha
  have hma : (m : ℝ) = 6 * (g : ℝ) - 1 := by
    rw [hm, Nat.cast_sub (by omega)]; push_cast; ring
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have ha2 : 2 ≤ a := by rw [ha, hma]; linarith
  let H : ℂ → ℂ⟦X⟧ := fun y => ((atY y (numerator g lam r Q) : ℂ[X]) : ℂ⟦X⟧) * p y ^ m
  have hHb : ∀ y ∈ U, CoeffBound (H y) (M * 1 ^ m) (k + m * (d + 1) + 1) R₁⁻¹ := fun y hy =>
    (hNY y (hU2 y hy)).mul hq.le hM (by positivity) ((hp y hy).1.pow hq.le zero_le_one m)
  have hqR : R₁⁻¹ * R₀ < 1 := by rw [inv_mul_lt_iff₀ hR₁, mul_one]; exact hR₀₁
  have hval : valueAt (H 1) (ρ 1) ≠ 0 := by
    have hx : R₁⁻¹ * ‖ρ 1‖ < 1 := lt_of_le_of_lt (by gcongr; exact hρR 1 hU1) hqR
    have hacN := (hNY 1 (hU2 1 hU1)).absConv hq.le hx
    have hacp := (hp 1 hU1).1.absConv hq.le hx
    obtain ⟨E, hE⟩ := (hp 1 hU1).2.1
    have h1 : valueAt (p 1) (ρ 1) ≠ 0 := by
      intro h
      have h2 : valueAt (p 1 ^ 2 * (E : ℂ⟦X⟧)) (ρ 1) = 1 := by rw [hE, valueAt_one]
      rw [valueAt_mul (hacp.pow 2) (absConv_polynomial _ _), valueAt_pow hacp, h] at h2
      norm_num at h2
    simp only [H]
    rw [valueAt_mul hacN (hacp.pow m), valueAt_pow hacp, valueAt_polynomial]
    exact mul_ne_zero (eval_numerator_ne_zero hg hQd hQ4 (hroot 1 hU1) hB) (pow_ne_zero _ h1)
  have hcf : ∀ n, DifferentiableOn ℂ (fun y => coeffAt g lam r n y) U := fun n => by
    unfold coeffAt
    fun_prop
  obtain ⟨V, hVU, hV, δ, c, h1, h2, h3, h4, h5, K, h6⟩ :=
    uniform_expansion hUo hU1 hcf hρd hR₀ hq.le hqR hρR hρre ha2 (by positivity)
      (fun y hy => (hp y hy).2.2) hHb hval
  have e1 : ((a : ℝ) : ℂ) = (6 * (g : ℂ) - 1) / 2 := by
    rw [ha, hma]; push_cast; ring
  have e2 : a - 1 = (6 * (g : ℝ) - 3) / 2 := by rw [ha, hma]; ring
  rw [e1] at h3
  rw [e2] at h6
  refine ⟨V, hV, ρ, δ, c, fun y hy => ?_, fun y hy => ?_, h1, h2, h3, h4, h5, K, 1, h6⟩
  · rw [← eval_atY]; exact hroot y (hVU hy)
  · exact eq_rho (hroot y (hVU hy)) (hρre y (hVU hy)) (lt_of_le_of_lt (hρR y (hVU hy)) hR₀₁)
      (hdom y (hVU hy))

end WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted
