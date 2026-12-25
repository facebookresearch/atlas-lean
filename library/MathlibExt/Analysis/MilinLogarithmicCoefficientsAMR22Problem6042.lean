/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Milin's conjecture on logarithmic coefficients (Hayman–Lingham Problem 6.42)

W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Problem 6.42 (P. L. Duren):
for `f ∈ S` write `log(f(z)/z) = 2 ∑ γₖ zᵏ`. Milin conjectured `∑_{n=1}^{N} ∑_{k=1}^{n} k |γₖ|² ≤
∑_{n=1}^{N} ∑_{k=1}^{n} 1/k`; is it true in general if `f` has real coefficients, or if `f` is
close-to-convex?
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import MathlibExt.Analysis.UnivalentClassSSharedDefs
import Mathlib.Analysis.Analytic.Uniqueness
import MathlibExt.Analysis.Complex.MilinInequality.Bounded

@[expose] public section

namespace MathlibExt.Analysis.MilinLogarithmicCoefficientsAMR22Problem6042Wanted

/-!
Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200, Problem 6.42 (P. L. Duren). UnsolvedMath record UM-02306042
(`AMR-022-6042`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Class `S` is `IsNormalizedUnivalent` (`MathlibExt.Analysis.UnivalentClassSSharedDefs`, shared with
Problem 6.78): `f` holomorphic and injective on the open unit disc with `f 0 = 0` and `f' 0 = 1`.
The logarithmic coefficients are given by a holomorphic `L` on the disc with `L 0 = 0`,
`exp (L z) = f z / z` for `z ≠ 0` (a branch of `log(f(z)/z)` through the removable extension at
`0`) and `L z = 2 ∑ γ (k+1) z^(k+1)`; for `f ∈ S` such `L` and `γ` exist, and the restriction of
`L` to the disc and the coefficients `γ k` for `k ≥ 1` are unique (`γ 0` is unconstrained, and `L`
is constrained only on the disc), so quantifying over them states the inequality for the actual
coefficients. The target is Milin's inequality, the displayed conjecture of Problem 6.42, for every
`f ∈ S`, which answers both sub-questions (real coefficients, close-to-convex) since those classes
lie in `S`.
-/

open MathlibExt.Analysis.UnivalentClassSShared

/-- `γ` are the logarithmic coefficients of `f`: there is `L`, holomorphic on the open unit disc,
with `L 0 = 0`, `exp (L z) = f z / z` for every `z ≠ 0` in the disc, and
`L z = 2 ∑_{k ≥ 1} γ k z ^ k` on the disc. So `L` is the branch of `log (f z / z)` through the
removable extension at the origin: the equation is imposed only for `z ≠ 0`, and `L 0 = 0`
separately (`γ 0` plays no role). -/
def IsLogCoeffs (f : ℂ → ℂ) (γ : ℕ → ℂ) : Prop :=
  ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → Complex.exp (L z) = f z / z) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ => 2 * γ (k + 1) * z ^ (k + 1)) (L z)

/-- Milin's conjecture (the displayed conjecture of Hayman–Lingham Problem 6.42): for every
`f ∈ S` with logarithmic coefficients `γ` and every `N ≥ 1`,
`∑_{n=1}^{N} ∑_{k=1}^{n} k |γ k|² ≤ ∑_{n=1}^{N} ∑_{k=1}^{n} 1 / k`. -/
def milinConjecture : Prop :=
  ∀ (f : ℂ → ℂ) (γ : ℕ → ℂ), IsNormalizedUnivalent f → IsLogCoeffs f γ → ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ‖γ k‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k

/-!
## Main result

`milinConjecture_holds` proves `milinConjecture`. The theorem is due to L. de Branges. The proof,
formalized here, deduces it from Milin's inequality for bounded univalent functions,
`MathlibExt.Analysis.Complex.MilinInequality.IsUnivalentSelfMap.sum_logCoeff_nonpos`.
-/

open Finset Metric Topology MathlibExt.Analysis.Complex.MilinInequality

/-- The sum of a power series is analytic at `0`, and its Taylor coefficients there are the
coefficients of the series. -/
private theorem taylor_of_hasSum {g : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ᶠ z in 𝓝 0, HasSum (fun n => z ^ n * c n) (g z)) :
    AnalyticAt ℂ g 0 ∧ ∀ k : ℕ, iteratedDeriv k g 0 / (k.factorial : ℂ) = c k := by
  have h1 : HasFPowerSeriesAt g (.ofScalars ℂ c) 0 := by
    simpa [hasFPowerSeriesAt_iff, FormalMultilinearSeries.coeff_ofScalars] using h
  refine ⟨h1.analyticAt, fun k => ?_⟩
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (·.coeff k) (h1.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h1)

/-- The term `g k` occurs `N + 1 - k` times in the double sum. -/
private theorem sum_sum_Icc (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 n, g k = ∑ k ∈ Icc 1 N, ((N : ℝ) + 1 - k) * g k := by
  rw [sum_comm' (t' := Icc 1 N) (s' := fun k => Icc k N)
    (by intro n k; simp only [mem_Icc]; omega)]
  refine sum_congr rfl fun k hk => ?_
  have := (mem_Icc.mp hk).2
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Milin's inequality for the dilate `z ↦ f (r * z) / r`, whose logarithmic coefficients are
`γ k * r ^ k`. -/
private theorem milin_dilate {f : ℂ → ℂ} {γ : ℕ → ℂ} (hf : IsNormalizedUnivalent f)
    (hγ : IsLogCoeffs f γ) (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 n, (k : ℝ) * ‖γ k * (r : ℂ) ^ k‖ ^ 2 ≤
      ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 n, (1 : ℝ) / k := by
  obtain ⟨hd, hi, h0, h1⟩ := hf
  obtain ⟨L, -, hL0, hexp, hsum⟩ := hγ
  obtain ⟨R, -, hω⟩ := exists_isUnivalentSelfMap_dilate hd hi h0
    (h1 ▸ (hd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt) hr0 hr1
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hball : ∀ᶠ z : ℂ in 𝓝 0, (r : ℂ) * z ∈ ball (0 : ℂ) 1 :=
    (by fun_prop : ContinuousAt (fun z : ℂ => (r : ℂ) * z) 0).eventually_mem
      (by simpa using ball_mem_nhds (0 : ℂ) one_pos)
  -- `L (r * z)` is the logarithm of `f (r * z) / (r * z)`; its coefficients are `2 * γ k * r ^ k`
  obtain ⟨ha, hc⟩ := taylor_of_hasSum (g := fun z => L (r * z))
    (c := fun k => if k = 0 then 0 else 2 * γ k * r ^ k) (by
      filter_upwards [hball] with z hz
      rw [← hasSum_nat_add_iff' 1]
      simpa [mul_pow, mul_comm, mul_left_comm, mul_assoc] using hsum _ hz)
  have h := hω.sum_logCoeff_nonpos ha (by simp [hL0]) (by
    filter_upwards [hball] with z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [h0]
    · rw [hexp _ hz (mul_ne_zero hr hz0)]
      push_cast
      field_simp) N
  rw [sum_sum_Icc, sum_sum_Icc, ← sub_nonpos, ← sum_sub_distrib]
  refine nonpos_of_mul_nonpos_right (a := 4) (le_of_eq_of_le ?_ h) four_pos
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [hc, ite_eq_right (by have := mem_Icc.mp hk; omega), mul_assoc, norm_mul (2 : ℂ),
    Complex.norm_ofNat]
  ring

/--
Resolved true: de Branges proved Milin's conjecture for the whole class `S` (Hayman–Lingham Update
6.1, referenced from Update 6.42), so the inequality holds in general and in particular for `f` with
real coefficients and for close-to-convex `f`. Source: W. K. Hayman and E. F. Lingham, Research
Problems in Function Theory, Fiftieth Anniversary Edition (2019), arXiv:1809.07200, Problem 6.42 (P.
L. Duren); resolution: L. de Branges, A proof of the Bieberbach conjecture, Acta Math. 154 (1985),
137-152; recorded in Hayman–Lingham, Update 6.42 and Update 6.1, Hayman–Lingham Update 6.1: "de
Branges proved Milin's conjecture ... ∑_{n=1}^{N} ∑_{k=1}^{n} k|γ_k|² ≤ ∑_{n=1}^{N} ∑_{k=1}^{n} 1/k
(Problem 6.42)" for the class S; Update 6.42: "See Update 6.1", https://doi.org/10.1007/BF02392821.
-/
public theorem milinConjecture_holds : milinConjecture := by
  intro f γ hf hγ N _
  have hc : IsClosed {r : ℝ | ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 n, (k : ℝ) * ‖γ k * (r : ℂ) ^ k‖ ^ 2 ≤
      ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 n, (1 : ℝ) / k} := isClosed_le (by fun_prop) continuous_const
  have h1 : (1 : ℝ) ∈ closure (Set.Ioo 0 1) := by simp [closure_Ioo]
  have hsub := hc.closure_subset_iff.mpr fun r (hr : r ∈ Set.Ioo 0 1) =>
    milin_dilate hf hγ N hr.1 hr.2
  simpa using hsub h1

end MathlibExt.Analysis.MilinLogarithmicCoefficientsAMR22Problem6042Wanted
