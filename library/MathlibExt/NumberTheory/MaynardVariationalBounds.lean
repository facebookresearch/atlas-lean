/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GPYMaynardSieveReduction
import MathlibExt.Probability.Distributions.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Fin.Tuple
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance

/-!
# Lower bounds for Maynard's variational quantity `M_k`

Maynard's Proposition 4.3(2) (J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
383-413; numbering of arXiv:1311.4600v3): the variational quantity
`MathlibExt.NumberTheory.GPYMaynard.maynardM` satisfies `M₁₀₅ > 4` (`four_lt_maynardM_105`).
That definition takes the supremum over bounded measurable profiles vanishing off the simplex, a
class containing an a.e.-equivalent, with the same `I_k` and `J_k^{(m)}`, of each of Maynard's
Riemann-integrable profiles; the two suprema agree because `I_k` and every `J_k^{(m)}` are
continuous for the `L²` norm on the simplex and Riemann-integrable profiles are dense there.

Proposition 4.3(3), `eventually_log_sub_lt_maynardM`, gives `M_k > log k - 2 log (log k) - 2` for
all sufficiently large `k`, from truncated product profiles.

For Proposition 4.3(1), `two_lt_maynardM_five` uses Maynard's polynomial (8.16) itself.
Integrating its square and the squares of its coordinate marginals by factorial moments
of the simplex gives the exact ratio `1417255/708216` in (8.17).

## Proof of `M₁₀₅ > 4`

Maynard (Section 8, display (8.15)) takes for `F` a polynomial in `∑ tᵢ` and `∑ tᵢ²`, a linear
combination of the `42` monomials `(1 - ∑ tᵢ)ᵇ (∑ tᵢ²)ᶜ` with `b + 2c ≤ 11` whose coefficients come
from a computer eigenvector calculation, and finds that the largest ratio on this family is
`4.0020697…`. We use instead the profile `Φ(t) = ∏ᵢ tᵢ^(-2/5) (1 - ∑ᵢ tᵢ)` on the open simplex
`Δ = {t ∈ ℝ¹⁰⁵ : tᵢ > 0, ∑ tᵢ < 1}`, whose functionals are Dirichlet integrals
(`ProbabilityTheory.lintegral_dirichletDensity`):

* `I₁₀₅(Φ) = ∫_Δ ∏ tᵢ^(-4/5) (1 - ∑ tᵢ)² dt = Γ(1/5)¹⁰⁵ Γ(3) / Γ(24)`;
* along each line in the direction `m`,
  `∫₀¹ Φ dtₘ = (25/24) ∏_{i ≠ m} tᵢ^(-2/5) (1 - ∑_{i ≠ m} tᵢ)^(8/5)`, so
  `J₁₀₅^{(m)}(Φ) = (625/576) Γ(1/5)¹⁰⁴ Γ(21/5) / Γ(25)`.

Since `Γ(21/5) = (1056/625) Γ(1/5)`, the ratio `(∑ₘ J₁₀₅^{(m)}(Φ)) / I₁₀₅(Φ)` is
`1155/288 > 4`. The profile `Φ` is unbounded, so we pass to the bounded truncations `min(Φ, M)`:
`I₁₀₅` can only decrease, and each `J₁₀₅^{(m)}` converges by dominated convergence, so some
truncation is an admissible profile with ratio above `4`. Finally `J_k^{(m)}(F) ≤ I_k(F)` for
bounded measurable `F` (Cauchy–Schwarz in `tₘ`, then Fubini), so the ratios are bounded by `k` and
the supremum `M_k` is not Mathlib's junk value `0`.
-/

@[expose] public section

open MathlibExt.NumberTheory.GPYMaynard MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace WantedExt.NumberTheory.MaynardVariationalBounds

/-- The unbounded test function `∏ xᵢ^(-2/5) (1 - ∑ xᵢ)` on the open simplex. -/
private noncomputable def testFn {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  if (∀ i, 0 < x i) ∧ ∑ i, x i < 1 then (∏ i, x i ^ (-(2 / 5 : ℝ))) * (1 - ∑ i, x i) else 0

/-- Dirichlet parameters `(1/5, …, 1/5, a)`. -/
private noncomputable def dirParam (N : ℕ) (a : ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun _ => (1 / 5 : ℝ)) a

private theorem dirParam_pos (N : ℕ) {a : ℝ} (ha : 0 < a) (i : Fin (N + 1)) :
    0 < dirParam N a i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [dirParam] using ha
  · simp [dirParam]

private theorem ofReal_testFn_sq {N : ℕ} (x : Fin N → ℝ) :
    ENNReal.ofReal (testFn x ^ 2) = dirichletDensity (dirParam N 3) x := by
  unfold testFn dirichletDensity dirParam
  split_ifs with h
  · congr 1
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [mul_pow, ← Finset.prod_pow]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (h.1 i).le]
      norm_num
    · rw [← Real.rpow_natCast]
      norm_num
  · simp

private theorem multiBeta_dirParam (N : ℕ) (a : ℝ) :
    multiBeta (dirParam N a) =
      Real.Gamma (1 / 5) ^ N * Real.Gamma a / Real.Gamma (N / 5 + a) := by
  unfold multiBeta dirParam
  rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf

private theorem mem_Icc_of_simplex {N : ℕ} {x : Fin N → ℝ}
    (h : (∀ i, 0 < x i) ∧ ∑ i, x i < 1) : x ∈ Icc (0 : Fin N → ℝ) 1 := by
  refine ⟨fun i => (h.1 i).le, fun i => ?_⟩
  have := Finset.single_le_sum (fun j _ => (h.1 j).le) (Finset.mem_univ i)
  simp only [Pi.one_apply]
  linarith [h.2]

private theorem testFn_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ testFn x := by
  unfold testFn
  split_ifs with h
  · exact mul_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (h.1 i).le _)
      (by linarith [h.2])
  · exact le_rfl

private theorem measurable_testFn (N : ℕ) : Measurable (testFn (N := N)) := by
  refine Measurable.ite (measurableSet_cornerSimplex N) ?_ measurable_const
  fun_prop

end WantedExt.NumberTheory.MaynardVariationalBounds

namespace MathlibExt.NumberTheory.MaynardVariationalBounds

open WantedExt.NumberTheory.MaynardVariationalBounds

/-- If `ENNReal.ofReal (f x ^ 2)` is the Dirichlet density with parameters `(1/5, …, 1/5, a)`
for every `x`, where `0 < a`, then `f ^ 2` is integrable on `ℝᴺ` and its integral over the cube
`[0, 1]ᴺ` is `multiBeta (dirParam N a)`. -/
private theorem integrable_sq_and_setIntegral_sq_eq_multiBeta {N : ℕ} {a : ℝ} (ha : 0 < a)
    {f : (Fin N → ℝ) → ℝ}
    (hf : ∀ x, ENNReal.ofReal (f x ^ 2) = dirichletDensity (dirParam N a) x) :
    Integrable (fun x => f x ^ 2) ∧
      ∫ x in Icc (0 : Fin N → ℝ) 1, f x ^ 2 = multiBeta (dirParam N a) := by
  have h1 : ∀ x, f x ^ 2 = (dirichletDensity (dirParam N a) x).toReal :=
    fun x => by rw [← hf, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hlin := lintegral_dirichletDensity (dirParam_pos N ha)
  simp_rw [h1]
  refine ⟨integrable_toReal_of_lintegral_ne_top (measurable_dirichletDensity _).aemeasurable
    (by rw [hlin]; exact ENNReal.ofReal_ne_top), ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
  · rw [integral_toReal (measurable_dirichletDensity _).aemeasurable
      (ae_of_all _ fun x => by rw [← hf]; exact ENNReal.ofReal_lt_top), hlin,
      ENNReal.toReal_ofReal (multiBeta_pos (dirParam_pos N ha) N.succ_ne_zero).le]
  · unfold dirichletDensity
    rw [ite_eq_right fun h => hx (mem_Icc_of_simplex h)]
    simp

end MathlibExt.NumberTheory.MaynardVariationalBounds

namespace WantedExt.NumberTheory.MaynardVariationalBounds

open MathlibExt.NumberTheory.MaynardVariationalBounds

private theorem integral_testFn_sq (N : ℕ) :
    ∫ x in Icc (0 : Fin N → ℝ) 1, testFn x ^ 2 = multiBeta (dirParam N 3) :=
  (integrable_sq_and_setIntegral_sq_eq_multiBeta (by norm_num) ofReal_testFn_sq).2

/-- The profile of the inner integral: `∏ yⱼ^(-2/5) (1 - ∑ yⱼ)^(8/5)` on the open simplex. -/
private noncomputable def psi {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  if (∀ j, 0 < y j) ∧ ∑ j, y j < 1 then
    (∏ j, y j ^ (-(2 / 5 : ℝ))) * (1 - ∑ j, y j) ^ (8 / 5 : ℝ) else 0

private theorem testFn_insertNth {n : ℕ} (m : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    testFn (Fin.insertNth m t y) =
      if (0 < t ∧ ∀ j, 0 < y j) ∧ t + ∑ j, y j < 1 then
        t ^ (-(2 / 5 : ℝ)) * (∏ j, y j ^ (-(2 / 5 : ℝ))) * (1 - (t + ∑ j, y j)) else 0 := by
  unfold testFn
  simp only [Fin.forall_iff_succAbove m, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    Fin.sum_univ_succAbove _ m, Fin.prod_univ_succAbove _ m]

private theorem rpow_three_fifths {t : ℝ} (ht : 0 ≤ t) :
    t ^ (3 / 5 : ℝ) = t ^ (-(2 / 5 : ℝ)) * t := by
  rw [← Real.rpow_add_one' ht (by norm_num)]
  norm_num

private theorem testFn_insertNth_of_not {n : ℕ} (m : Fin (n + 1)) (y : Fin n → ℝ)
    (hy : ¬((∀ j, 0 < y j) ∧ ∑ j, y j < 1)) (t : ℝ) : testFn (Fin.insertNth m t y) = 0 := by
  rw [testFn_insertNth, ite_eq_right]
  rintro ⟨⟨ht, hpos⟩, hsum⟩
  exact hy ⟨hpos, by linarith⟩

/-- The line integral of the test function: for `y` in the open simplex,
`∫₀¹ testFn (insertNth m t y) dt = (25/24) ∏ yⱼ^(-2/5) (1 - ∑ yⱼ)^(8/5)`. -/
private theorem integral_testFn_insertNth {n : ℕ} (m : Fin (n + 1)) (y : Fin n → ℝ) :
    IntervalIntegrable (fun t => testFn (Fin.insertNth m t y)) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, testFn (Fin.insertNth m t y) = 25 / 24 * psi y := by
  by_cases hy : (∀ j, 0 < y j) ∧ ∑ j, y j < 1
  · set c := ∏ j, y j ^ (-(2 / 5 : ℝ)) with hc
    set w := 1 - ∑ j, y j with hw
    have hw0 : 0 < w := by rw [hw]; linarith [hy.2]
    have hsum0 : 0 ≤ ∑ j, y j := Finset.sum_nonneg fun j _ => (hy.1 j).le
    have hw1 : w ≤ 1 := by rw [hw]; linarith
    have key : ∀ t, testFn (Fin.insertNth m t y) =
        if 0 < t ∧ t < w then c * (t ^ (-(2 / 5 : ℝ)) * (w - t)) else 0 := by
      intro t
      rw [testFn_insertNth]
      by_cases ht : 0 < t ∧ t < w
      · rw [ite_eq_left ⟨⟨ht.1, hy.1⟩, by rw [hw] at ht; linarith [ht.2]⟩, ite_eq_left ht, hw]
        ring
      · rw [ite_eq_right ht, ite_eq_right]
        rintro ⟨⟨h1, _⟩, h2⟩
        exact ht ⟨h1, by rw [hw]; linarith⟩
    set g : ℝ → ℝ := fun t => c * w * t ^ (-(2 / 5 : ℝ)) - c * t ^ (3 / 5 : ℝ) with hg
    have hEq1 : EqOn (fun t => testFn (Fin.insertNth m t y)) g (uIcc 0 w) := by
      intro t ht
      rw [uIcc_of_le hw0.le] at ht
      simp only [key, hg]
      split_ifs with h
      · rw [rpow_three_fifths ht.1]
        ring
      · rcases eq_or_lt_of_le ht.1 with h0 | h0
        · subst h0
          rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
          ring
        · have hwt : t = w := le_antisymm ht.2 (not_lt.mp fun h' => h ⟨h0, h'⟩)
          subst hwt
          rw [rpow_three_fifths ht.1]
          ring
    have hEq2 : EqOn (fun t => testFn (Fin.insertNth m t y)) (fun _ => 0) (uIcc w 1) := by
      intro t ht
      rw [uIcc_of_le hw1] at ht
      simp only [key]
      rw [ite_eq_right]
      rintro ⟨_, h⟩
      linarith [ht.1]
    have hgi : IntervalIntegrable g volume 0 w :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul (c * w)).sub
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul c)
    have hi1 : IntervalIntegrable (fun t => testFn (Fin.insertNth m t y)) volume 0 w :=
      (intervalIntegrable_congr (hEq1.mono uIoc_subset_uIcc)).mpr hgi
    have hi2 : IntervalIntegrable (fun t => testFn (Fin.insertNth m t y)) volume w 1 :=
      (intervalIntegrable_congr (hEq2.mono uIoc_subset_uIcc)).mpr intervalIntegrable_const
    refine ⟨hi1.trans hi2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_congr hEq1, intervalIntegral.integral_congr hEq2,
      intervalIntegral.integral_zero, add_zero, hg,
      intervalIntegral.integral_sub
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul (c * w))
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul c),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
    have hpsi : psi y = c * w ^ (8 / 5 : ℝ) := by
      unfold psi
      rw [ite_eq_left hy]
    rw [hpsi, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    have e1 : w ^ (-(2 / 5 : ℝ) + 1) = w ^ (3 / 5 : ℝ) := by norm_num
    have e2 : w ^ ((3 / 5 : ℝ) + 1) = w ^ (3 / 5 : ℝ) * w := Real.rpow_add_one' hw0.le (by norm_num)
    have e3 : w ^ (8 / 5 : ℝ) = w ^ (3 / 5 : ℝ) * w := by
      rw [← e2]
      norm_num
    rw [e1, e2, e3]
    ring
  · have h0 : ∀ t, testFn (Fin.insertNth m t y) = 0 := testFn_insertNth_of_not m y hy
    simp_rw [h0]
    refine ⟨intervalIntegrable_const, ?_⟩
    unfold psi
    rw [ite_eq_right hy]
    simp

/-! ### The unit cube as a product of probability spaces -/

/-- Lebesgue measure on `[0, 1]`. -/
private noncomputable abbrev μ₁ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private theorem isProbabilityMeasure_μ₁ : IsProbabilityMeasure μ₁ :=
  ⟨by simp [Real.volume_Icc]⟩

attribute [local instance] isProbabilityMeasure_μ₁

private theorem restrict_Icc_eq_pi (N : ℕ) :
    volume.restrict (Icc (0 : Fin N → ℝ) 1) = Measure.pi fun _ => μ₁ := by
  have h : Icc (0 : Fin N → ℝ) 1 = Set.univ.pi fun _ => Icc (0 : ℝ) 1 := by
    rw [← Set.pi_univ_Icc]
    rfl
  rw [h, volume_pi, Measure.restrict_pi_pi]

private theorem measurePreserving_removeNth {n : ℕ} (m : Fin (n + 1)) :
    MeasurePreserving (fun x : Fin (n + 1) → ℝ => Fin.removeNth m x)
      (Measure.pi fun _ => μ₁) (Measure.pi fun _ => μ₁) :=
  measurePreserving_snd.comp (measurePreserving_piFinSuccAbove (fun _ => μ₁) m)

private theorem integral_comp_removeNth {n : ℕ} (m : Fin (n + 1)) {K : (Fin n → ℝ) → ℝ}
    (hK : AEStronglyMeasurable K (Measure.pi fun _ => μ₁)) :
    ∫ x, K (Fin.removeNth m x) ∂(Measure.pi fun _ => μ₁) = ∫ y, K y ∂(Measure.pi fun _ => μ₁) := by
  have h := measurePreserving_removeNth m
  rw [← h.map_eq] at hK ⊢
  exact (integral_map h.measurable.aemeasurable hK).symm

/-- Measurability of a line integral in the direction `m`. -/
private theorem stronglyMeasurable_lineIntegral {n : ℕ} (m : Fin (n + 1))
    {H : (Fin (n + 1) → ℝ) → ℝ} (hH : Measurable H) :
    StronglyMeasurable fun x : Fin (n + 1) → ℝ => ∫ t, H (Function.update x m t) ∂μ₁ :=
  StronglyMeasurable.integral_prod_right'
    (f := fun p : (Fin (n + 1) → ℝ) × ℝ => H (Function.update p.1 m p.2))
    (hH.comp measurable_update').stronglyMeasurable

/-- Fubini in the direction `m` for a bounded measurable function on the cube. -/
private theorem integral_lineIntegral {n : ℕ} (m : Fin (n + 1)) {G : (Fin (n + 1) → ℝ) → ℝ}
    (hG : Measurable G) {C : ℝ} (hC : ∀ x, |G x| ≤ C) :
    ∫ x, (∫ t, G (Function.update x m t) ∂μ₁) ∂(Measure.pi fun _ => μ₁) =
      ∫ x, G x ∂(Measure.pi fun _ => μ₁) := by
  set K : (Fin n → ℝ) → ℝ := fun y => ∫ t, G (Fin.insertNth m t y) ∂μ₁ with hK
  have hKm : StronglyMeasurable K :=
    StronglyMeasurable.integral_prod_right'
      (f := fun p : (Fin n → ℝ) × ℝ => G (Fin.insertNth m p.2 p.1))
      (hG.comp ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) m).symm.measurable.comp
        measurable_swap)).stronglyMeasurable
  have h1 : (fun x : Fin (n + 1) → ℝ => ∫ t, G (Function.update x m t) ∂μ₁) =
      fun x => K (Fin.removeNth m x) := by
    funext x
    simp only [hK, Fin.insertNth_removeNth]
  rw [h1, integral_comp_removeNth m hKm.aestronglyMeasurable]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) m
  have h2 := hmp.integral_comp'
    (fun p => G ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) m).symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at h2
  rw [h2, integral_prod_symm]
  · rfl
  · refine Integrable.of_bound ((hG.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable) C
      (ae_of_all _ fun p => ?_)
    simpa [Real.norm_eq_abs] using hC _

/-! ### `J_k^{(m)} ≤ I_k`, so the ratios defining `M_k` are bounded -/

/-- For `f` bounded and measurable, `(∫₀¹ f)² ≤ ∫₀¹ f²`. -/
private theorem sq_integral_le {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ t, |f t| ≤ C) :
    (∫ t, f t ∂μ₁) ^ 2 ≤ ∫ t, f t ^ 2 ∂μ₁ := by
  have hfi : Integrable f μ₁ := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using hC t)
  have hgi : Integrable ((fun x : ℝ => x ^ 2) ∘ f) μ₁ := Integrable.of_bound
    (hf.pow_const 2).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun t => by
      simp only [Function.comp, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC t) 2)
  exact (even_two.convexOn_pow : ConvexOn ℝ univ fun x : ℝ => x ^ 2).map_integral_le
    (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _) hfi hgi

private theorem intervalIntegral_eq_μ₁ (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂μ₁ := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

private theorem maynardJ_eq {n : ℕ} (m : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ) :
    maynardJ (n + 1) m F =
      ∫ x, (∫ t, F (Function.update x m t) ∂μ₁) ^ 2 ∂(Measure.pi fun _ => μ₁) := by
  unfold maynardJ
  simp_rw [intervalIntegral_eq_μ₁]
  rw [restrict_Icc_eq_pi]

private theorem maynardI_eq (N : ℕ) (F : (Fin N → ℝ) → ℝ) :
    maynardI N F = ∫ x, F x ^ 2 ∂(Measure.pi fun _ => μ₁) := by
  unfold maynardI
  rw [restrict_Icc_eq_pi]

end WantedExt.NumberTheory.MaynardVariationalBounds

namespace MathlibExt.NumberTheory.MaynardVariationalBounds

open WantedExt.NumberTheory.MaynardVariationalBounds

attribute [local instance] isProbabilityMeasure_μ₁

/-- **`J_k^{(m)}(F) ≤ I_k(F)` for bounded measurable profiles.** For every `k = n + 1 ≥ 1`, every
coordinate `m : Fin k` and every measurable `F : ℝᵏ → ℝ` with `|F x| ≤ C` for all `x`, Maynard's
functionals satisfy `J_k^{(m)}(F) ≤ I_k(F)`: by the Cauchy–Schwarz inequality,
`(∫₀¹ F dtₘ)² ≤ ∫₀¹ F² dtₘ` along every line in the direction `m`, and Fubini's theorem integrates
this over the other coordinates of the unit cube.

Source: derived here. -/
theorem maynardJ_le_maynardI {n : ℕ} (m : Fin (n + 1)) {F : (Fin (n + 1) → ℝ) → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    maynardJ (n + 1) m F ≤ maynardI (n + 1) F := by
  rw [maynardJ_eq, maynardI_eq]
  have hC2 : ∀ x, |F x ^ 2| ≤ C ^ 2 := fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  rw [← integral_lineIntegral m (hF.pow_const 2) hC2]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) ?_ (ae_of_all _ fun x => ?_)
  · refine Integrable.of_bound
      (stronglyMeasurable_lineIntegral m (hF.pow_const 2)).aestronglyMeasurable (C ^ 2)
      (ae_of_all _ fun x => ?_)
    have h := norm_integral_le_of_norm_le_const (μ := μ₁)
      (f := fun t => F (Function.update x m t) ^ 2) (C := C ^ 2)
      (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using hC2 _)
    simpa using h
  · exact sq_integral_le (hF.comp (measurable_update x)) (fun t => hC _)

end MathlibExt.NumberTheory.MaynardVariationalBounds

namespace WantedExt.NumberTheory.MaynardVariationalBounds

open MathlibExt.NumberTheory.MaynardVariationalBounds

attribute [local instance] isProbabilityMeasure_μ₁

private theorem maynardRatio_le {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℝ}
    (hF : IsMaynardProfile (n + 1) F) : maynardRatio (n + 1) F ≤ n + 1 := by
  have hI := maynardI_pos hF
  obtain ⟨hFm, ⟨C, hC⟩, -, -, -⟩ := hF
  unfold maynardRatio
  rw [div_le_iff₀ hI]
  calc ∑ m, maynardJ (n + 1) m F ≤ ∑ _m : Fin (n + 1), maynardI (n + 1) F :=
        Finset.sum_le_sum fun m _ => maynardJ_le_maynardI m hFm hC
    _ = (n + 1) * maynardI (n + 1) F := by simp

private theorem bddAbove_maynardRatio (n : ℕ) :
    BddAbove (maynardRatio (n + 1) '' {F | IsMaynardProfile (n + 1) F}) := by
  refine ⟨n + 1, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  exact maynardRatio_le hF

/-! ### `J_k^{(m)}` of the test function -/

private theorem ofReal_psi_sq {n : ℕ} (y : Fin n → ℝ) :
    ENNReal.ofReal (psi y ^ 2) = dirichletDensity (dirParam n (21 / 5)) y := by
  unfold psi dirichletDensity dirParam
  split_ifs with h
  · congr 1
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [mul_pow, ← Finset.prod_pow]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (h.1 i).le]
      norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [h.2])]
      norm_num
  · simp

private theorem integrable_psi_sq (n : ℕ) :
    Integrable (fun y : Fin n → ℝ => psi y ^ 2) :=
  (integrable_sq_and_setIntegral_sq_eq_multiBeta (by norm_num) ofReal_psi_sq).1

private theorem integral_psi_sq (n : ℕ) :
    ∫ y, psi y ^ 2 ∂(Measure.pi fun _ : Fin n => μ₁) = multiBeta (dirParam n (21 / 5)) := by
  rw [← restrict_Icc_eq_pi]
  exact (integrable_sq_and_setIntegral_sq_eq_multiBeta (by norm_num) ofReal_psi_sq).2

private theorem measurable_psi (n : ℕ) : Measurable (psi (n := n)) := by
  refine Measurable.ite (measurableSet_cornerSimplex n) ?_ measurable_const
  fun_prop

private theorem lineIntegral_testFn {n : ℕ} (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    ∫ t, testFn (Function.update x m t) ∂μ₁ = 25 / 24 * psi (Fin.removeNth m x) := by
  rw [← intervalIntegral_eq_μ₁, ← (integral_testFn_insertNth m (Fin.removeNth m x)).2]
  simp only [Fin.insertNth_removeNth]

private theorem maynardJ_testFn {n : ℕ} (m : Fin (n + 1)) :
    maynardJ (n + 1) m testFn = 625 / 576 * multiBeta (dirParam n (21 / 5)) := by
  rw [maynardJ_eq]
  simp_rw [lineIntegral_testFn]
  refine (integral_comp_removeNth m (K := fun y => (25 / 24 * psi y) ^ 2)
    (((measurable_psi n).const_mul _).pow_const 2).aestronglyMeasurable).trans ?_
  simp_rw [mul_pow]
  rw [integral_const_mul, integral_psi_sq]
  norm_num

/-! ### Truncations of the test function -/

/-- The truncation `min (testFn x) M`, a bounded admissible profile. -/
private noncomputable def truncFn {N : ℕ} (M : ℕ) (x : Fin N → ℝ) : ℝ := min (testFn x) M

private theorem measurable_truncFn (N M : ℕ) : Measurable (truncFn (N := N) M) :=
  (measurable_testFn N).min measurable_const

private theorem truncFn_nonneg {N : ℕ} (M : ℕ) (x : Fin N → ℝ) : 0 ≤ truncFn M x :=
  le_min (testFn_nonneg x) (Nat.cast_nonneg M)

private theorem truncFn_le {N : ℕ} (M : ℕ) (x : Fin N → ℝ) : truncFn M x ≤ testFn x :=
  min_le_left _ _

private theorem abs_truncFn_le {N : ℕ} (M : ℕ) (x : Fin N → ℝ) : |truncFn M x| ≤ M := by
  rw [abs_of_nonneg (truncFn_nonneg M x)]
  exact min_le_right _ _

private theorem truncFn_eq_zero {N : ℕ} (M : ℕ) {x : Fin N → ℝ} (hx : x ∉ maynardSimplex N) :
    truncFn M x = 0 := by
  have h : testFn x = 0 := by
    unfold testFn
    rw [ite_eq_right]
    intro h
    exact hx ⟨fun i => (h.1 i).le, h.2.le⟩
  simp [truncFn, h]

private theorem tendsto_truncFn {N : ℕ} (x : Fin N → ℝ) :
    Tendsto (fun M : ℕ => truncFn M x) atTop (𝓝 (testFn x)) := by
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_ge_atTop ⌈testFn x⌉₊] with M hM
  exact min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hM))

private theorem integrable_testFn_sq (N : ℕ) : Integrable (fun x : Fin N → ℝ => testFn x ^ 2) :=
  (integrable_sq_and_setIntegral_sq_eq_multiBeta (by norm_num) ofReal_testFn_sq).1

private theorem maynardI_truncFn_le (N M : ℕ) : maynardI N (truncFn M) ≤ maynardI N testFn := by
  unfold maynardI
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    (integrable_testFn_sq N).integrableOn (ae_of_all _ fun x => ?_)
  exact pow_le_pow_left₀ (truncFn_nonneg M x) (truncFn_le M x) 2

private theorem integrable_psi_sq_pi (n : ℕ) :
    Integrable (fun y : Fin n → ℝ => psi y ^ 2) (Measure.pi fun _ => μ₁) := by
  rw [← restrict_Icc_eq_pi n]
  exact (integrable_psi_sq n).integrableOn

private theorem integrable_lineTestFn {n : ℕ} (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    Integrable (fun t => testFn (Function.update x m t)) μ₁ := by
  have h := (integral_testFn_insertNth m (Fin.removeNth m x)).1
  simp only [Fin.insertNth_removeNth] at h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
  exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr h

/-- `J_k^{(m)}` of the truncations tends to `J_k^{(m)}` of the test function (dominated
convergence, first along each line and then on the cube). -/
private theorem tendsto_maynardJ_truncFn {n : ℕ} (m : Fin (n + 1)) :
    Tendsto (fun M : ℕ => maynardJ (n + 1) m (truncFn M)) atTop
      (𝓝 (maynardJ (n + 1) m testFn)) := by
  simp_rw [maynardJ_eq]
  refine tendsto_integral_of_dominated_convergence
    (fun x => (∫ t, testFn (Function.update x m t) ∂μ₁) ^ 2) (fun M => ?_) ?_ (fun M => ?_) ?_
  · exact ((stronglyMeasurable_lineIntegral m (measurable_truncFn _ M)).pow 2).aestronglyMeasurable
  · simp_rw [lineIntegral_testFn]
    refine ((measurePreserving_removeNth m).integrable_comp
      (g := fun y => (25 / 24 * psi y) ^ 2)
      (((measurable_psi n).const_mul _).pow_const 2).aestronglyMeasurable).mpr ?_
    simp_rw [mul_pow]
    exact (integrable_psi_sq_pi n).const_mul _
  · refine ae_of_all _ fun x => ?_
    have h0 : 0 ≤ ∫ t, truncFn M (Function.update x m t) ∂μ₁ :=
      integral_nonneg fun t => truncFn_nonneg M _
    have h1 : ∫ t, truncFn M (Function.update x m t) ∂μ₁ ≤
        ∫ t, testFn (Function.update x m t) ∂μ₁ :=
      integral_mono (Integrable.of_bound
        ((measurable_truncFn _ M).comp (measurable_update x)).aestronglyMeasurable M
        (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using abs_truncFn_le M _))
        (integrable_lineTestFn m x) fun t => truncFn_le M _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ h0 h1 2
  · refine ae_of_all _ fun x => Tendsto.pow ?_ 2
    refine tendsto_integral_of_dominated_convergence (fun t => testFn (Function.update x m t))
      (fun M => ((measurable_truncFn _ M).comp (measurable_update x)).aestronglyMeasurable)
      (integrable_lineTestFn m x) (fun M => ae_of_all _ fun t => ?_)
      (ae_of_all _ fun t => tendsto_truncFn _)
    rw [Real.norm_eq_abs, abs_of_nonneg (truncFn_nonneg M _)]
    exact truncFn_le M _

/-! ### The numerical inequality -/

/-- The numerical inequality `4 I₁₀₅(Φ) < 105 J₁₀₅^{(m)}(Φ)`: the ratio is `1155/288`. -/
private theorem key_inequality :
    4 * multiBeta (dirParam 105 3) < 105 * (625 / 576 * multiBeta (dirParam 104 (21 / 5))) := by
  rw [multiBeta_dirParam, multiBeta_dirParam]
  have h24 : ((105 : ℕ) : ℝ) / 5 + 3 = 24 := by norm_num
  have h25 : ((104 : ℕ) : ℝ) / 5 + 21 / 5 = 24 + 1 := by norm_num
  rw [h24, h25, Real.Gamma_add_one (s := 24) (by norm_num)]
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hG215 : Real.Gamma (21 / 5) = 1056 / 625 * Real.Gamma (1 / 5) := by
    rw [show (21 / 5 : ℝ) = 16 / 5 + 1 by norm_num, Real.Gamma_add_one (s := 16 / 5) (by norm_num),
      show (16 / 5 : ℝ) = 11 / 5 + 1 by norm_num, Real.Gamma_add_one (s := 11 / 5) (by norm_num),
      show (11 / 5 : ℝ) = 6 / 5 + 1 by norm_num, Real.Gamma_add_one (s := 6 / 5) (by norm_num),
      show (6 / 5 : ℝ) = 1 / 5 + 1 by norm_num, Real.Gamma_add_one (s := 1 / 5) (by norm_num)]
    ring
  rw [hG3, hG215]
  have hG : 0 < Real.Gamma (1 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have hG24 : 0 < Real.Gamma 24 := Real.Gamma_pos_of_pos (by norm_num)
  have hX : 0 < Real.Gamma (1 / 5) ^ 105 / Real.Gamma 24 := by positivity
  have e1 : 4 * (Real.Gamma (1 / 5) ^ 105 * 2 / Real.Gamma 24) =
      8 * (Real.Gamma (1 / 5) ^ 105 / Real.Gamma 24) := by ring
  have e2 : 105 * (625 / 576 * (Real.Gamma (1 / 5) ^ 104 * (1056 / 625 * Real.Gamma (1 / 5)) /
      (24 * Real.Gamma 24))) = 1155 / 144 * (Real.Gamma (1 / 5) ^ 105 / Real.Gamma 24) := by
    field_simp
    ring
  rw [e1, e2]
  linarith

/-- **`M₁₀₅ > 4`.** Maynard's variational quantity for `k = 105` exceeds `4` (Maynard, *Small gaps
between primes*, arXiv:1311.4600v3, Proposition 4.3(2)). -/
theorem four_lt_maynardM_105 : 4 < maynardM 105 := by
  set Ival := multiBeta (dirParam 105 3) with hIval
  set Jval := 625 / 576 * multiBeta (dirParam 104 (21 / 5)) with hJval
  have hI : maynardI 105 testFn = Ival := integral_testFn_sq 105
  have hJlim : ∀ m : Fin 105,
      Tendsto (fun M : ℕ => maynardJ 105 m (truncFn M)) atTop (𝓝 Jval) := fun m => by
    have h := tendsto_maynardJ_truncFn (n := 104) m
    rwa [maynardJ_testFn] at h
  have hJpos : 0 < Jval :=
    mul_pos (by norm_num) (multiBeta_pos (dirParam_pos 104 (by norm_num)) (by omega))
  have hsum : Tendsto (fun M : ℕ => ∑ m : Fin 105, maynardJ 105 m (truncFn M)) atTop
      (𝓝 (105 * Jval)) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin 105)) fun m _ => hJlim m
    simpa using h
  obtain ⟨M, hM1, hM2⟩ := ((hsum.eventually (lt_mem_nhds key_inequality)).and
    (eventually_all.2 fun m => (hJlim m).eventually (lt_mem_nhds hJpos))).exists
  have hIM : maynardI 105 (truncFn M) ≤ Ival := hI ▸ maynardI_truncFn_le 105 M
  have hIpos : 0 < maynardI 105 (truncFn M) := lt_of_lt_of_le (hM2 0)
    (maynardJ_le_maynardI (n := 104) 0 (measurable_truncFn _ M) (abs_truncFn_le M))
  have hprof : IsMaynardProfile 105 (truncFn M) :=
    ⟨measurable_truncFn _ M, ⟨M, abs_truncFn_le M⟩, fun x hx => truncFn_eq_zero M hx,
      hIpos.ne', fun m => (hM2 m).ne'⟩
  have hratio : 4 < maynardRatio 105 (truncFn M) := by
    unfold maynardRatio
    rw [lt_div_iff₀ hIpos]
    linarith
  exact lt_of_lt_of_le hratio (le_csSup (bddAbove_maynardRatio 104) ⟨truncFn M, hprof, rfl⟩)


/-- The open simplex used in the Dirichlet integral. -/
private def openSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

/-- The simplex slack `1 - ∑ xᵢ`. -/
private noncomputable def slack {n : ℕ} (x : Fin n → ℝ) : ℝ := 1 - ∑ i, x i

/-- The second power sum `∑ xᵢ²`. -/
private noncomputable def sumSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

/-- A monomial in the coordinates and the slack, extended by zero off the open simplex. -/
private noncomputable def simplexMonomial {n : ℕ} (a : Fin n → ℕ) (b : ℕ) : (Fin n → ℝ) → ℝ :=
  (openSimplex n).indicator fun x => (∏ i, x i ^ a i) * slack x ^ b

/-- The Dirichlet integral with integer parameters is the factorial moment of a monomial. -/
private theorem simplexMonomial_integral {n : ℕ} (a : Fin n → ℕ) (b : ℕ) :
    Integrable (simplexMonomial a b) ∧
      ∫ x, simplexMonomial a b x =
        (∏ i, ((a i).factorial : ℝ)) * b.factorial / ((∑ i, a i) + b + n).factorial := by
  let α : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n => (a i : ℝ) + 1) ((b : ℝ) + 1)
  have hα (i : Fin (n + 1)) : 0 < α i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [α, Fin.snoc_last, Fin.snoc_castSucc] <;> positivity
  have hrepr (x : Fin n → ℝ) : simplexMonomial a b x = (dirichletDensity α x).toReal := by
    by_cases hx : x ∈ openSimplex n
    · have hx' : (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := hx
      rw [simplexMonomial, indicator_of_mem hx, dirichletDensity, ite_eq_left hx',
        ENNReal.toReal_ofReal]
      · simp only [α, Fin.snoc_castSucc, Fin.snoc_last, add_sub_cancel_right, Real.rpow_natCast,
          slack]
      · have hs : 0 ≤ 1 - ∑ i, x i := sub_nonneg.mpr hx'.2.le
        exact mul_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx'.1 i).le _)
          (Real.rpow_nonneg hs _)
    · have hx' : ¬((∀ i, 0 < x i) ∧ ∑ i, x i < 1) := hx
      rw [simplexMonomial, indicator_of_notMem hx, dirichletDensity, ite_eq_right hx',
        ENNReal.toReal_zero]
  have hmass := lintegral_dirichletDensity hα
  have hmeas : AEMeasurable (dirichletDensity α) volume :=
    (measurable_dirichletDensity α).aemeasurable
  have hfin : ∀ᵐ x ∂volume, dirichletDensity α x < ∞ := by
    refine ae_of_all _ fun x => ?_
    unfold dirichletDensity
    split_ifs <;> simp
  have hsum : ∑ i, α i = (((∑ i, a i) + b + n : ℕ) : ℝ) + 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [α, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_sum]
    ring
  rw [show simplexMonomial a b = fun x => (dirichletDensity α x).toReal from funext hrepr]
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas (by rw [hmass]; exact ENNReal.ofReal_ne_top),
    ?_⟩
  rw [integral_toReal hmeas hfin, hmass,
    ENNReal.toReal_ofReal (multiBeta_pos hα (Nat.succ_ne_zero n)).le,
    multiBeta, hsum, Fin.prod_univ_castSucc]
  simp only [α, Fin.snoc_castSucc, Fin.snoc_last, Real.Gamma_nat_eq_factorial]


/-- Moment integrands for powers of the slack and second power sum. -/
private noncomputable def simplexMoment {n : ℕ} (b p : ℕ) : (Fin n → ℝ) → ℝ :=
  (openSimplex n).indicator fun x => slack x ^ b * sumSq x ^ p

private theorem sum_single_exponent {n : ℕ} (i : Fin n) (e : ℕ) :
    ∑ j, Pi.single i e j = e := by
  simp [Pi.single_apply, Finset.sum_ite_eq']

private theorem prod_single_pow {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (e : ℕ) :
    ∏ j, x j ^ Pi.single i e j = x i ^ e := by
  simp_rw [Pi.single_apply, apply_ite, pow_zero]
  simp [Finset.prod_ite_eq']

private theorem prod_single_factorial {n : ℕ} (i : Fin n) (e : ℕ) :
    ∏ j, (((Pi.single i e : Fin n → ℕ) j).factorial : ℝ) = e.factorial := by
  simp_rw [Pi.single_apply, apply_ite, Nat.factorial_zero, Nat.cast_one]
  simp [Finset.prod_ite_eq']

private theorem prod_pair_factorial {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    ∏ k, (((Pi.single i 2 + Pi.single j 2 : Fin n → ℕ) k).factorial : ℝ) = 4 := by
  let a (i : Fin n) : Fin n → ℕ := Pi.single i 2
  change (∏ k, ((a i k + a j k).factorial : ℝ)) = 4
  have he (k : Fin n) : ((a i k + a j k).factorial : ℝ) =
      (a i k).factorial * (a j k).factorial := by
    by_cases hk : k = i
    · subst k
      simp [a, h]
    · simp [a, Pi.single_apply, hk]
  simp_rw [he, Finset.prod_mul_distrib, a, prod_single_factorial]
  norm_num [Nat.factorial]

/-- The factorial coefficients for `1`, `∑ xᵢ²`, and `(∑ xᵢ²)²` respectively.
The last coefficient counts the diagonal and off-diagonal terms of the square. -/
private def momentCoeff (n p : ℕ) : ℕ :=
  match p with
  | 0 => 1
  | 1 => 2 * n
  | _ => n * (20 + 4 * n)

/-- The first three moments of the second power sum, with an arbitrary slack exponent. -/
private theorem simplexMoment_integral (n b p : ℕ) (hp : p ≤ 2) :
    Integrable (simplexMoment (n := n) b p) ∧
      ∫ x, simplexMoment (n := n) b p x =
        (momentCoeff n p : ℝ) * b.factorial / (n + b + 2 * p).factorial := by
  obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  · have he : simplexMoment (n := n) b 0 = simplexMonomial (fun _ => 0) b := by
      simp [simplexMoment, simplexMonomial]
    rw [he]
    simpa [momentCoeff, add_comm b n] using simplexMonomial_integral (fun _ : Fin n => 0) b
  · let a (i : Fin n) : Fin n → ℕ := Pi.single i 2
    have he : simplexMoment (n := n) b 1 = fun x => ∑ i, simplexMonomial (a i) b x := by
      funext x
      by_cases hx : x ∈ openSimplex n
      · simp only [simplexMoment, simplexMonomial, indicator_of_mem hx, pow_one, a,
          prod_single_pow, sumSq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · simp [simplexMoment, simplexMonomial, indicator_of_notMem hx]
    rw [he]
    have hi (i : Fin n) := (simplexMonomial_integral (a i) b).1
    refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
    rw [integral_finsetSum _ fun i _ => hi i]
    simp_rw [(simplexMonomial_integral _ b).2, a, sum_single_exponent, prod_single_factorial]
    have hn : 2 + b + n = n + b + 2 := by omega
    simp only [hn, show (2 : ℕ).factorial = 2 by decide, momentCoeff, Nat.cast_mul,
      Nat.cast_ofNat, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · let a (i j : Fin n) : Fin n → ℕ := Pi.single i 2 + Pi.single j 2
    have he : simplexMoment (n := n) b 2 = fun x => ∑ i, ∑ j, simplexMonomial (a i j) b x := by
      funext x
      by_cases hx : x ∈ openSimplex n
      · simp only [simplexMoment, simplexMonomial, indicator_of_mem hx, sumSq, pow_two,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show (∏ k, x k ^ a i j k) = x i ^ 2 * x j ^ 2 by
          simp only [a, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_single_pow]]
        ring
      · simp [simplexMoment, simplexMonomial, indicator_of_notMem hx]
    rw [he]
    have hi (i j : Fin n) := (simplexMonomial_integral (a i j) b).1
    have hj (i : Fin n) : Integrable fun x => ∑ j, simplexMonomial (a i j) b x :=
      integrable_finsetSum _ fun j _ => hi i j
    refine ⟨integrable_finsetSum _ (fun i _ => hj i), ?_⟩
    rw [integral_finsetSum _ fun i _ => hj i]
    have hm (i j : Fin n) : ∫ x, simplexMonomial (a i j) b x =
        (4 + if j = i then 20 else 0) * b.factorial / (n + b + 4).factorial := by
      rw [(simplexMonomial_integral _ _).2]
      have hs : ∑ k, a i j k = 4 := by
        simp [a, Finset.sum_add_distrib]
      rw [hs, show 4 + b + n = n + b + 4 by omega]
      congr 2
      by_cases hij : j = i
      · subst j
        change (∏ k, (((Pi.single i 2 + Pi.single i 2 : Fin n → ℕ) k).factorial : ℝ)) = _
        rw [← Pi.single_add]
        norm_num [prod_single_factorial, Nat.factorial]
      · change (∏ k, (((Pi.single i 2 + Pi.single j 2 : Fin n → ℕ) k).factorial : ℝ)) = _
        rw [prod_pair_factorial (Ne.symm hij), ite_eq_right hij, add_zero]
    simp_rw [integral_finsetSum _ fun j _ => hi _ j, hm, ← Finset.sum_div, ← Finset.sum_mul]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, momentCoeff,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring

/-- A polynomial affine in the second power sum, represented by its terms
`(coefficient, slack degree, second-power-sum degree)`. -/
private noncomputable def slackPolynomial {m : ℕ} (terms : Fin m → ℝ × ℕ × Fin 2)
    (w q : ℝ) : ℝ :=
  ∑ i, (terms i).1 * w ^ (terms i).2.1 * q ^ ((terms i).2.2 : ℕ)

/-- The evaluated moment, as a factorial quotient. -/
private noncomputable def momentValue (n b p : ℕ) : ℝ :=
  (momentCoeff n p : ℝ) * b.factorial / (n + b + 2 * p).factorial

/-- Squaring and integrating a polynomial uses the moments of the pairwise products of its terms. -/
private theorem integral_sq_slackPolynomial (n : ℕ) {m : ℕ} (terms : Fin m → ℝ × ℕ × Fin 2) :
    (∫ x, ((openSimplex n).indicator (fun x => slackPolynomial terms (slack x) (sumSq x)) x) ^ 2) =
      ∑ i, ∑ j, (terms i).1 * (terms j).1 *
        momentValue n ((terms i).2.1 + (terms j).2.1) ((terms i).2.2.val + (terms j).2.2.val) := by
  let f (i j : Fin m) : (Fin n → ℝ) → ℝ := fun x => (terms i).1 * (terms j).1 *
    simplexMoment ((terms i).2.1 + (terms j).2.1) ((terms i).2.2.val + (terms j).2.2.val) x
  have hmoment (i j : Fin m) := simplexMoment_integral n ((terms i).2.1 + (terms j).2.1)
    ((terms i).2.2.val + (terms j).2.2.val) (by
      have hi := (terms i).2.2.isLt
      have hj := (terms j).2.2.isLt
      omega)
  have hfi (i j : Fin m) : Integrable (f i j) := (hmoment i j).1.const_mul _
  have hf (i : Fin m) : Integrable fun x => ∑ j, f i j x :=
    integrable_finsetSum _ fun j _ => hfi i j
  have he (x : Fin n → ℝ) :
      ((openSimplex n).indicator (fun x => slackPolynomial terms (slack x) (sumSq x)) x) ^ 2 =
        ∑ i, ∑ j, f i j x := by
    by_cases hx : x ∈ openSimplex n
    · simp only [slackPolynomial, indicator_of_mem hx, pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [f, simplexMoment, indicator_of_mem hx, pow_add]
      ring
    · simp [f, simplexMoment, indicator_of_notMem hx]
  simp_rw [he, integral_finsetSum _ fun i _ => hf i, integral_finsetSum _ fun j _ => hfi _ j]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [f, integral_const_mul, (hmoment i j).2, momentValue]

/-- Maynard's polynomial (8.16) in the slack `w = 1 - P₁` and second power sum `q = P₂`. -/
private noncomputable def fivePolynomial (w q : ℝ) : ℝ :=
  w * q + (7 / 10) * w ^ 2 + q / 14 - (3 / 14) * w

/-- Maynard's polynomial extended by zero off the open simplex. -/
private noncomputable def fiveProfile {n : ℕ} : (Fin n → ℝ) → ℝ :=
  (openSimplex n).indicator fun x => fivePolynomial (slack x) (sumSq x)

/-- The polynomial obtained by integrating one coordinate of Maynard's polynomial. -/
private noncomputable def fiveMarginalPolynomial (w q : ℝ) : ℝ :=
  (w ^ 2 / 2 + w / 14) * q + w ^ 4 / 12 + (9 / 35) * w ^ 3 - (3 / 28) * w ^ 2

/-- The marginal profile, zero where the remaining coordinates are outside the open simplex. -/
private noncomputable def fiveMarginal {n : ℕ} : (Fin n → ℝ) → ℝ :=
  (openSimplex n).indicator fun x => fiveMarginalPolynomial (slack x) (sumSq x)

private theorem integral_fivePolynomial (w q : ℝ) :
    (∫ t in (0 : ℝ)..w, fivePolynomial (w - t) (q + t ^ 2)) = fiveMarginalPolynomial w q := by
  have he (t : ℝ) : fivePolynomial (w - t) (q + t ^ 2) =
      -t ^ 3 + (w + 7 / 10 + 1 / 14) * t ^ 2 + (-q - 7 / 5 * w + 3 / 14) * t +
        fivePolynomial w q := by
    unfold fivePolynomial
    ring
  simp_rw [he]
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 w :=
    hf.intervalIntegrable _ _
  repeat rw [intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop))]
  rw [intervalIntegral.integral_const_mul (-q - 7 / 5 * w + 3 / 14) (fun t : ℝ => t)]
  simp only [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, integral_pow,
    integral_id, intervalIntegral.integral_const, smul_eq_mul, fivePolynomial,
    fiveMarginalPolynomial]
  ring

private theorem openSimplex_insertNth {n : ℕ} (m : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    Fin.insertNth m t y ∈ openSimplex (n + 1) ↔ t ∈ Ioo 0 (slack y) ∧ y ∈ openSimplex n := by
  simp only [openSimplex, mem_ofPred_eq, Fin.forall_iff_succAbove m, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ m, slack, mem_Ioo]
  constructor
  · rintro ⟨⟨ht, hy⟩, hsum⟩
    exact ⟨⟨ht, by linarith⟩, hy, by linarith⟩
  · rintro ⟨⟨ht, hsum⟩, hy, _⟩
    exact ⟨⟨ht, hy⟩, by linarith⟩

private theorem integral_fiveProfile_insertNth {n : ℕ} (m : Fin (n + 1)) (y : Fin n → ℝ) :
    (∫ t in (0 : ℝ)..1, fiveProfile (Fin.insertNth m t y)) = fiveMarginal y := by
  by_cases hy : y ∈ openSimplex n
  · have hy' : (∀ i, 0 < y i) ∧ ∑ i, y i < 1 := hy
    have hw₀ : 0 ≤ slack y := sub_nonneg.mpr hy'.2.le
    have hw₁ : slack y ≤ 1 := sub_le_self _ (Finset.sum_nonneg fun i _ => (hy'.1 i).le)
    let P (t : ℝ) := fivePolynomial (slack y - t) (sumSq y + t ^ 2)
    have he (t : ℝ) : fiveProfile (Fin.insertNth m t y) = (Ioo 0 (slack y)).indicator P t := by
      by_cases ht : t ∈ Ioo 0 (slack y)
      · rw [fiveProfile, indicator_of_mem ((openSimplex_insertNth m t y).mpr ⟨ht, hy⟩),
          indicator_of_mem ht]
        simp only [P, slack, sumSq, Fin.sum_univ_succAbove _ m, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove]
        congr 1 <;> ring
      · rw [fiveProfile, indicator_of_notMem (fun h => ht ((openSimplex_insertNth m t y).mp h).1),
          indicator_of_notMem ht]
    have hs : Function.support (fun t => fiveProfile (Fin.insertNth m t y)) ⊆ Ioc (0 : ℝ) 1 := by
      intro t ht
      by_contra ht'
      apply ht
      change fiveProfile (Fin.insertNth m t y) = 0
      rw [he, indicator_of_notMem]
      exact fun h => ht' ⟨h.1, h.2.le.trans hw₁⟩
    rw [intervalIntegral.integral_eq_integral_of_support_subset hs]
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hw₀, fiveMarginal, indicator_of_mem hy]
    exact integral_fivePolynomial (slack y) (sumSq y)
  · have he (t : ℝ) : fiveProfile (Fin.insertNth m t y) = 0 := by
      rw [fiveProfile, indicator_of_notMem (fun h => hy ((openSimplex_insertNth m t y).mp h).2)]
    simp [he, fiveMarginal, indicator_of_notMem hy]

private theorem setIntegral_openSimplex_sq {n : ℕ} (P : (Fin n → ℝ) → ℝ) :
    ∫ x in Icc (0 : Fin n → ℝ) 1, ((openSimplex n).indicator P x) ^ 2 =
      ∫ x, ((openSimplex n).indicator P x) ^ 2 := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [indicator_of_notMem (fun h => hx (mem_Icc_of_simplex h)), zero_pow (by decide)]

private theorem maynardI_fiveProfile : maynardI 5 fiveProfile = 29509 / 1222452000 := by
  let terms : Fin 4 → ℝ × ℕ × Fin 2 := ![(1, 1, 1), (7 / 10, 2, 0), (1 / 14, 0, 1), (-3 / 14, 1, 0)]
  have hp (w q : ℝ) : fivePolynomial w q = slackPolynomial terms w q := by
    norm_num [fivePolynomial, slackPolynomial, terms, Fin.sum_univ_succ]
    ring
  change (∫ x in Icc (0 : Fin 5 → ℝ) 1, fiveProfile x ^ 2) = _
  rw [fiveProfile, setIntegral_openSimplex_sq]
  simp_rw [hp]
  rw [integral_sq_slackPolynomial]
  norm_num [terms, Fin.sum_univ_succ, momentValue, momentCoeff, Nat.factorial]

private theorem maynardJ_fiveProfile (m : Fin 5) :
    maynardJ 5 m fiveProfile = 40493 / 4191264000 := by
  have hline (x : Fin 5 → ℝ) :
      ∫ t, fiveProfile (Function.update x m t) ∂μ₁ = fiveMarginal (Fin.removeNth m x) := by
    simpa only [Fin.insertNth_removeNth, intervalIntegral_eq_μ₁] using
      integral_fiveProfile_insertNth m (Fin.removeNth m x)
  rw [maynardJ_eq (n := 4)]
  simp_rw [hline]
  have hm : Measurable (fiveMarginal (n := 4)) := by
    refine Measurable.indicator ?_ (measurableSet_cornerSimplex _)
    unfold fiveMarginalPolynomial slack sumSq
    fun_prop
  rw [integral_comp_removeNth m (K := fun y => fiveMarginal y ^ 2)
    (hm.pow_const 2).aestronglyMeasurable, ← restrict_Icc_eq_pi, fiveMarginal,
    setIntegral_openSimplex_sq]
  let terms : Fin 5 → ℝ × ℕ × Fin 2 :=
    ![(1 / 2, 2, 1), (1 / 14, 1, 1), (1 / 12, 4, 0), (9 / 35, 3, 0), (-3 / 28, 2, 0)]
  have hp (w q : ℝ) : fiveMarginalPolynomial w q = slackPolynomial terms w q := by
    norm_num [fiveMarginalPolynomial, slackPolynomial, terms, Fin.sum_univ_succ]
    ring
  simp_rw [hp]
  rw [integral_sq_slackPolynomial]
  norm_num [terms, Fin.sum_univ_succ, momentValue, momentCoeff, Nat.factorial]

private theorem isMaynardProfile_fiveProfile : IsMaynardProfile 5 fiveProfile := by
  have hc : Continuous (fun x : Fin 5 → ℝ => fivePolynomial (slack x) (sumSq x)) := by
    unfold fivePolynomial slack sumSq
    fun_prop
  refine ⟨hc.measurable.indicator (measurableSet_cornerSimplex _), ?_, ?_, ?_, ?_⟩
  · have hcompact : IsCompact (Icc (0 : Fin 5 → ℝ) 1) := isCompact_Icc
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ openSimplex 5
    · rw [fiveProfile, indicator_of_mem hx, ← Real.norm_eq_abs]
      exact (hC x (mem_Icc_of_simplex hx)).trans (le_max_left _ _)
    · rw [fiveProfile, indicator_of_notMem hx, abs_zero]
      exact le_max_right _ _
  · intro x hx
    rw [fiveProfile, indicator_of_notMem]
    intro h
    have hs : (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := h
    exact hx ⟨fun i => (hs.1 i).le, hs.2.le⟩
  · rw [maynardI_fiveProfile]
    norm_num
  · intro m
    rw [maynardJ_fiveProfile]
    norm_num

/-- **`M₅ > 2`.** Maynard's variational quantity for `k = 5` exceeds `2` (Maynard, *Small gaps
between primes*, arXiv:1311.4600v3, Proposition 4.3(1)). -/
theorem two_lt_maynardM_five : 2 < maynardM 5 := by
  have hratio : maynardRatio 5 fiveProfile = 1417255 / 708216 := by
    change (∑ m : Fin 5, maynardJ 5 m fiveProfile) / maynardI 5 fiveProfile = _
    simp only [maynardI_fiveProfile, maynardJ_fiveProfile, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hM : maynardRatio 5 fiveProfile ≤ maynardM 5 :=
    le_csSup (bddAbove_maynardRatio 4) ⟨fiveProfile, isMaynardProfile_fiveProfile, rfl⟩
  rw [hratio] at hM
  exact lt_of_lt_of_le (by norm_num) hM

/-! ### `M₆ > 2 / 0.971`

For `k = 6` the profile `F(t) = (1 - ∑ tᵢ) + (∑ tᵢ²) / 4` on the simplex, a polynomial of the
shape of Maynard's (8.16), has `I₆(F) = 19/268800` and `J₆^{(m)}(F) = 13/532224` for every `m`, by
the same factorial moments of the simplex, so its ratio is `1300/627 = 2.0733…`. This exceeds
`2 / 0.971 = 2.0597…`, the threshold for detecting two primes in admissible `6`-tuples at level of
distribution `0.971` (D. A. Goldston, J. Pintz and C. Y. Yıldırım, *Primes in tuples I*,
arXiv:math/0508185v1, Theorem 1, second sentence; J. Maynard, *Small gaps between primes*,
arXiv:1311.4600v3, Proposition 4.2). -/

/-- The polynomial `w + q / 4` in the slack `w = 1 - P₁` and second power sum `q = P₂`. -/
private noncomputable def sixPolynomial (w q : ℝ) : ℝ :=
  w + q / 4

/-- The `k = 6` profile extended by zero off the open simplex. -/
private noncomputable def sixProfile {n : ℕ} : (Fin n → ℝ) → ℝ :=
  (openSimplex n).indicator fun x => sixPolynomial (slack x) (sumSq x)

/-- The polynomial obtained by integrating one coordinate of `sixPolynomial`. -/
private noncomputable def sixMarginalPolynomial (w q : ℝ) : ℝ :=
  w ^ 2 / 2 + q * w / 4 + w ^ 3 / 12

/-- The marginal of the `k = 6` profile, zero off the open simplex. -/
private noncomputable def sixMarginal {n : ℕ} : (Fin n → ℝ) → ℝ :=
  (openSimplex n).indicator fun x => sixMarginalPolynomial (slack x) (sumSq x)

private theorem integral_sixPolynomial (w q : ℝ) :
    (∫ t in (0 : ℝ)..w, sixPolynomial (w - t) (q + t ^ 2)) = sixMarginalPolynomial w q := by
  have he (t : ℝ) : sixPolynomial (w - t) (q + t ^ 2) =
      (1 / 4) * t ^ 2 + (-1) * t + sixPolynomial w q := by
    unfold sixPolynomial
    ring
  simp_rw [he]
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 w :=
    hf.intervalIntegrable _ _
  repeat rw [intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop))]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul,
    sixPolynomial, sixMarginalPolynomial]
  ring

private theorem integral_sixProfile_insertNth {n : ℕ} (m : Fin (n + 1)) (y : Fin n → ℝ) :
    (∫ t in (0 : ℝ)..1, sixProfile (Fin.insertNth m t y)) = sixMarginal y := by
  by_cases hy : y ∈ openSimplex n
  · have hy' : (∀ i, 0 < y i) ∧ ∑ i, y i < 1 := hy
    have hw₀ : 0 ≤ slack y := sub_nonneg.mpr hy'.2.le
    have hw₁ : slack y ≤ 1 := sub_le_self _ (Finset.sum_nonneg fun i _ => (hy'.1 i).le)
    let P (t : ℝ) := sixPolynomial (slack y - t) (sumSq y + t ^ 2)
    have he (t : ℝ) : sixProfile (Fin.insertNth m t y) = (Ioo 0 (slack y)).indicator P t := by
      by_cases ht : t ∈ Ioo 0 (slack y)
      · rw [sixProfile, indicator_of_mem ((openSimplex_insertNth m t y).mpr ⟨ht, hy⟩),
          indicator_of_mem ht]
        simp only [P, slack, sumSq, Fin.sum_univ_succAbove _ m, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove]
        congr 1 <;> ring
      · rw [sixProfile, indicator_of_notMem (fun h => ht ((openSimplex_insertNth m t y).mp h).1),
          indicator_of_notMem ht]
    have hs : Function.support (fun t => sixProfile (Fin.insertNth m t y)) ⊆ Ioc (0 : ℝ) 1 := by
      intro t ht
      by_contra ht'
      apply ht
      change sixProfile (Fin.insertNth m t y) = 0
      rw [he, indicator_of_notMem]
      exact fun h => ht' ⟨h.1, h.2.le.trans hw₁⟩
    rw [intervalIntegral.integral_eq_integral_of_support_subset hs]
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hw₀, sixMarginal, indicator_of_mem hy]
    exact integral_sixPolynomial (slack y) (sumSq y)
  · have he (t : ℝ) : sixProfile (Fin.insertNth m t y) = 0 := by
      rw [sixProfile, indicator_of_notMem (fun h => hy ((openSimplex_insertNth m t y).mp h).2)]
    simp [he, sixMarginal, indicator_of_notMem hy]

private theorem maynardI_sixProfile : maynardI 6 sixProfile = 19 / 268800 := by
  let terms : Fin 2 → ℝ × ℕ × Fin 2 := ![(1, 1, 0), (1 / 4, 0, 1)]
  have hp (w q : ℝ) : sixPolynomial w q = slackPolynomial terms w q := by
    norm_num [sixPolynomial, slackPolynomial, terms, Fin.sum_univ_succ]
    ring
  change (∫ x in Icc (0 : Fin 6 → ℝ) 1, sixProfile x ^ 2) = _
  rw [sixProfile, setIntegral_openSimplex_sq]
  simp_rw [hp]
  rw [integral_sq_slackPolynomial]
  norm_num [terms, Fin.sum_univ_succ, momentValue, momentCoeff, Nat.factorial]

private theorem maynardJ_sixProfile (m : Fin 6) :
    maynardJ 6 m sixProfile = 13 / 532224 := by
  have hline (x : Fin 6 → ℝ) :
      ∫ t, sixProfile (Function.update x m t) ∂μ₁ = sixMarginal (Fin.removeNth m x) := by
    simpa only [Fin.insertNth_removeNth, intervalIntegral_eq_μ₁] using
      integral_sixProfile_insertNth m (Fin.removeNth m x)
  rw [maynardJ_eq (n := 5)]
  simp_rw [hline]
  have hm : Measurable (sixMarginal (n := 5)) := by
    refine Measurable.indicator ?_ (measurableSet_cornerSimplex _)
    unfold sixMarginalPolynomial slack sumSq
    fun_prop
  rw [integral_comp_removeNth m (K := fun y => sixMarginal y ^ 2)
    (hm.pow_const 2).aestronglyMeasurable, ← restrict_Icc_eq_pi, sixMarginal,
    setIntegral_openSimplex_sq]
  let terms : Fin 3 → ℝ × ℕ × Fin 2 := ![(1 / 2, 2, 0), (1 / 4, 1, 1), (1 / 12, 3, 0)]
  have hp (w q : ℝ) : sixMarginalPolynomial w q = slackPolynomial terms w q := by
    norm_num [sixMarginalPolynomial, slackPolynomial, terms, Fin.sum_univ_succ]
    ring
  simp_rw [hp]
  rw [integral_sq_slackPolynomial]
  norm_num [terms, Fin.sum_univ_succ, momentValue, momentCoeff, Nat.factorial]

private theorem isMaynardProfile_sixProfile : IsMaynardProfile 6 sixProfile := by
  have hc : Continuous (fun x : Fin 6 → ℝ => sixPolynomial (slack x) (sumSq x)) := by
    unfold sixPolynomial slack sumSq
    fun_prop
  refine ⟨hc.measurable.indicator (measurableSet_cornerSimplex _), ?_, ?_, ?_, ?_⟩
  · have hcompact : IsCompact (Icc (0 : Fin 6 → ℝ) 1) := isCompact_Icc
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ openSimplex 6
    · rw [sixProfile, indicator_of_mem hx, ← Real.norm_eq_abs]
      exact (hC x (mem_Icc_of_simplex hx)).trans (le_max_left _ _)
    · rw [sixProfile, indicator_of_notMem hx, abs_zero]
      exact le_max_right _ _
  · intro x hx
    rw [sixProfile, indicator_of_notMem]
    intro h
    have hs : (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := h
    exact hx ⟨fun i => (hs.1 i).le, hs.2.le⟩
  · rw [maynardI_sixProfile]
    norm_num
  · intro m
    rw [maynardJ_sixProfile]
    norm_num

end WantedExt.NumberTheory.MaynardVariationalBounds

namespace MathlibExt.NumberTheory.MaynardVariationalBounds

open WantedExt.NumberTheory.MaynardVariationalBounds

/-- **`M₆ ≥ 1300/627`.** Maynard's variational quantity for `k = 6` is at least `1300/627`, the
ratio `(∑ₘ J₆^{(m)}(F)) / I₆(F)` of the profile `F(t) = (1 - ∑ tᵢ) + (∑ tᵢ²) / 4` on the simplex.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), Section 8: the profile has the form (8.1) with
`P = (1 - P₁) + P₂ / 4`, and `I₆(F) = 19/268800` and `J₆^{(m)}(F) = 13/532224` follow from the
factorial moments of the simplex as in Lemmas 8.1 and 8.2. This profile and the value `1300/627`
are derived here. -/
theorem div_le_maynardM_six : (1300 : ℝ) / 627 ≤ maynardM 6 := by
  have hratio : maynardRatio 6 sixProfile = 1300 / 627 := by
    change (∑ m : Fin 6, maynardJ 6 m sixProfile) / maynardI 6 sixProfile = _
    simp only [maynardI_sixProfile, maynardJ_sixProfile, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hM : maynardRatio 6 sixProfile ≤ maynardM 6 :=
    le_csSup (bddAbove_maynardRatio 5) ⟨sixProfile, isMaynardProfile_sixProfile, rfl⟩
  rwa [hratio] at hM

/-- **`M₆ > 2 / 0.971`.** Maynard's variational quantity for `k = 6` exceeds `2000/971`, which is
what level of distribution `0.971` needs to give two primes in every admissible `6`-tuple.

Sources: D. A. Goldston, J. Pintz and C. Y. Yıldırım, *Primes in tuples I*, Ann. of Math. 170
(2009) 819–862 (arXiv:math/0508185v1), Theorem 1, second sentence; J. Maynard, *Small gaps
between primes*, Ann. of Math. 181 (2015) 383–413 (arXiv:1311.4600v3), Proposition 4.2 (two
primes when `θ M_k / 2 > 1`). The bound follows here from `div_le_maynardM_six`. -/
theorem two_thousand_div_971_lt_maynardM_six : (2000 : ℝ) / 971 < maynardM 6 :=
  lt_of_lt_of_le (by norm_num) div_le_maynardM_six

end MathlibExt.NumberTheory.MaynardVariationalBounds

namespace WantedExt.NumberTheory.MaynardVariationalBounds

open MathlibExt.NumberTheory.MaynardVariationalBounds

private theorem pi_density (N : ℕ) {w : ℝ → ℝ} (hw0 : ∀ t, 0 ≤ w t) (hwi : Integrable w μ₁)
    [IsProbabilityMeasure (μ₁.withDensity (fun t => ENNReal.ofReal (w t)))] :
    Measure.pi (fun _ : Fin N => μ₁.withDensity (fun t => ENNReal.ofReal (w t))) =
      (Measure.pi (fun _ : Fin N => μ₁)).withDensity
        (fun x => ENNReal.ofReal (∏ i, w (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
    · congr 1
      funext i
      rw [withDensity_apply _ (hs i), ← ofReal_integral_eq_lintegral_ofReal
        hwi.integrableOn (ae_of_all _ hw0)]
    · intro i _
      exact integral_nonneg hw0
  · exact Integrable.fintype_prod fun _ => hwi.integrableOn
  · exact ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hw0 (x i)

private theorem probability_density {w : ℝ → ℝ} (hw0 : ∀ t, 0 ≤ w t)
    (hwi : Integrable w μ₁) (hw1 : ∫ t, w t ∂μ₁ = 1) :
    IsProbabilityMeasure (μ₁.withDensity (fun t => ENNReal.ofReal (w t))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ hw0), hw1, ENNReal.ofReal_one]

private theorem density_support {w : ℝ → ℝ} (hw : Measurable w) {T : ℝ}
    (hs : ∀ t, w t ≠ 0 → t ∈ Icc 0 T) :
    ∀ᵐ t ∂μ₁.withDensity (fun t => ENNReal.ofReal (w t)), t ∈ Icc 0 T := by
  have hm : Measurable (fun t => ENNReal.ofReal (w t)) := ENNReal.measurable_ofReal.comp hw
  rw [ae_withDensity_iff hm]
  exact ae_of_all _ fun t ht => hs t (fun h => ht (by simp [h]))

private theorem integral_density {w : ℝ → ℝ} (hw : Measurable w)
    (hw0 : ∀ t, 0 ≤ w t) (f : ℝ → ℝ) :
    ∫ t, f t ∂μ₁.withDensity (fun t => ENNReal.ofReal (w t)) =
      ∫ t, w t * f t ∂μ₁ := by
  have hm : Measurable (fun t => ENNReal.ofReal (w t)) := ENNReal.measurable_ofReal.comp hw
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]

private theorem simplex_mass (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hX : MemLp (id : ℝ → ℝ) 2 ν) (T : ℝ)
    (hgap : 0 < 1 - T - N * ∫ t, t ∂ν) :
    1 - N * ProbabilityTheory.variance id ν / (1 - T - N * ∫ t, t ∂ν) ^ 2 ≤
      (Measure.pi (fun _ : Fin N => ν)).real {x | ∑ i, x i ≤ 1 - T} := by
  let S : (Fin N → ℝ) → ℝ := fun x => ∑ i, x i
  have hXi (i : Fin N) : MemLp (fun x : Fin N → ℝ => x i) 2
      (Measure.pi (fun _ => ν)) := hX.comp_measurePreserving (measurePreserving_eval _ i)
  have hS : MemLp S 2 (Measure.pi (fun _ => ν)) := memLp_finsetSum _ fun i _ => hXi i
  have hmean : ∫ x, S x ∂Measure.pi (fun _ => ν) = N * ∫ t, t ∂ν := by
    rw [integral_finsetSum]
    · simp_rw [integral_eval (μ := fun _ : Fin N => ν)]
      simp
    · exact fun i _ => (hXi i).integrable (by norm_num)
  have hvar : ProbabilityTheory.variance S (Measure.pi (fun _ => ν)) =
      N * ProbabilityTheory.variance id ν := by
    simpa [S, Finset.sum_fn] using ProbabilityTheory.variance_sum_pi (ι := Fin N) (fun _ => hX)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hS hgap
  rw [hmean, hvar] at hcheb
  have hnonneg : 0 ≤ N * ProbabilityTheory.variance id ν /
      (1 - T - N * ∫ t, t ∂ν) ^ 2 := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (ProbabilityTheory.variance_nonneg _ _)) (sq_nonneg _)
  have hreal : (Measure.pi (fun _ : Fin N => ν)).real
      {x | 1 - T - N * ∫ t, t ∂ν ≤ |S x - N * ∫ t, t ∂ν|} ≤
        N * ProbabilityTheory.variance id ν / (1 - T - N * ∫ t, t ∂ν) ^ 2 := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal hnonneg)
  have hbad : (Measure.pi (fun _ : Fin N => ν)).real {x | 1 - T < S x} ≤
      N * ProbabilityTheory.variance id ν / (1 - T - N * ∫ t, t ∂ν) ^ 2 := by
    refine (measureReal_mono ?_).trans hreal
    intro x hx
    change 1 - T < S x at hx
    exact (by linarith : 1 - T - N * ∫ t, t ∂ν ≤ S x - N * ∫ t, t ∂ν).trans
      (le_abs_self _)
  have hm : MeasurableSet {x | 1 - T < S x} := measurableSet_lt measurable_const
    (by fun_prop)
  have heq : {x : Fin N → ℝ | S x ≤ 1 - T} = {x | 1 - T < S x}ᶜ := by
    ext x
    simp
  rw [heq, measureReal_compl (measurableSet_lt measurable_const (by fun_prop)), probReal_univ]
  linarith

private noncomputable def factor (c T t : ℝ) : ℝ :=
  (Icc 0 T).indicator (fun t => 1 / (1 + c * t)) t

private theorem measurable_factor (c T : ℝ) : Measurable (factor c T) := by
  unfold factor
  exact (by fun_prop : Measurable (fun t : ℝ => 1 / (1 + c * t))).indicator measurableSet_Icc

private theorem factor_bounds {c T : ℝ} (hc : 0 < c) (t : ℝ) :
    0 ≤ factor c T t ∧ factor c T t ≤ 1 := by
  unfold factor
  by_cases ht : t ∈ Icc 0 T
  · rw [indicator_of_mem ht]
    have hct := mul_nonneg hc.le ht.1
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  · simp [ht]

private theorem factor_support {c T : ℝ} {t : ℝ} (ht : factor c T t ≠ 0) :
    t ∈ Icc 0 T := by
  by_contra h
  exact ht (indicator_of_notMem h _)

private theorem integral_factor_restrict {c T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ∫ t, factor c T t ∂μ₁ = ∫ t in (0 : ℝ)..T, 1 / (1 + c * t) := by
  unfold factor μ₁
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict
    measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc le_rfl hT1),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hT0]

private noncomputable def prodProfile (N : ℕ) (g : ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  {x : Fin N → ℝ | ∑ i, x i ≤ 1}.indicator (fun x => ∏ i, g (x i)) x

private theorem measurable_prodProfile (N : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (prodProfile N g) := by
  unfold prodProfile
  exact (by fun_prop : Measurable (fun x : Fin N → ℝ => ∏ i, g (x i))).indicator
    (measurableSet_le (by fun_prop) measurable_const)

private theorem prodProfile_bounds (N : ℕ) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1) (x : Fin N → ℝ) :
    0 ≤ prodProfile N g x ∧ prodProfile N g x ≤ 1 := by
  unfold prodProfile
  by_cases hx : ∑ i, x i ≤ 1
  · rw [indicator_of_mem hx]
    exact ⟨Finset.prod_nonneg fun i _ => (hg _).1,
      Finset.prod_le_one₀ (fun i _ => (hg _).1) (fun i _ => (hg _).2)⟩
  · simp [hx]

private theorem prodProfile_support (N : ℕ) {g : ℝ → ℝ} {T : ℝ}
    (hg : ∀ t, g t ≠ 0 → t ∈ Icc 0 T) {x : Fin N → ℝ} (hx : x ∉ maynardSimplex N) :
    prodProfile N g x = 0 := by
  unfold prodProfile
  by_cases hs : ∑ i, x i ≤ 1
  · rw [indicator_of_mem hs]
    by_contra hp
    apply hx
    refine ⟨fun i => (hg (x i) ?_).1, hs⟩
    intro hi
    exact hp (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  · exact indicator_of_notMem hs _

private theorem prodProfile_insertNth {n : ℕ} (m : Fin (n + 1)) (g : ℝ → ℝ)
    (t : ℝ) (y : Fin n → ℝ) :
    prodProfile (n + 1) g (Fin.insertNth m t y) =
      if t + ∑ i, y i ≤ 1 then g t * ∏ i, g (y i) else 0 := by
  unfold prodProfile
  simp only [indicator_apply, mem_ofPred_eq, Fin.sum_univ_succAbove _ m,
    Fin.prod_univ_succAbove _ m, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private theorem integral_prodProfile_insertNth {n : ℕ} (m : Fin (n + 1)) {g : ℝ → ℝ}
    {T : ℝ} (hg : ∀ t, g t ≠ 0 → t ∈ Icc 0 T) {y : Fin n → ℝ}
    (hy : ∑ i, y i ≤ 1 - T) :
    ∫ t, prodProfile (n + 1) g (Fin.insertNth m t y) ∂μ₁ =
      (∫ t, g t ∂μ₁) * ∏ i, g (y i) := by
  have heq : ∀ t, prodProfile (n + 1) g (Fin.insertNth m t y) = g t * ∏ i, g (y i) := by
    intro t
    rw [prodProfile_insertNth]
    by_cases ht : g t = 0
    · simp [ht]
    · rw [ite_eq_left (by linarith [(hg t ht).2])]
  simp_rw [heq]
  exact integral_mul_const _ _

private theorem weighted_mass (N : ℕ) {g : ℝ → ℝ} (hg : Measurable g)
    (hg1 : ∀ t, 0 ≤ g t ∧ g t ≤ 1) {v : ℝ} (hv : 0 < v)
    (hv_eq : ∫ t, g t ^ 2 ∂μ₁ = v) (s : Set (Fin N → ℝ)) (hs : MeasurableSet s) :
    ∫ x in s, ∏ i, g (x i) ^ 2 ∂Measure.pi (fun _ => μ₁) =
      v ^ N * (Measure.pi (fun _ : Fin N =>
        μ₁.withDensity (fun t => ENNReal.ofReal (g t ^ 2 / v)))).real s := by
  have hw0 : ∀ t, 0 ≤ g t ^ 2 / v := fun t => div_nonneg (sq_nonneg _) hv.le
  have hwi : Integrable (fun t => g t ^ 2 / v) μ₁ := by
    refine Integrable.of_bound ((hg.pow_const 2).div_const v).aestronglyMeasurable (1 / v)
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 t)]
    gcongr
    exact pow_le_one₀ (hg1 t).1 (hg1 t).2
  have hw1 : ∫ t, g t ^ 2 / v ∂μ₁ = 1 := by
    rw [integral_div, hv_eq, div_self hv.ne']
  let := probability_density hw0 hwi hw1
  rw [pi_density N hw0 hwi, withDensity_real_apply_eq_integral]
  · simp_rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hw0 _)]
    simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      integral_div]
    exact (mul_div_cancel₀ _ (pow_ne_zero _ hv.ne')).symm
  · exact (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
  · exact ae_of_all _ fun _ _ => ENNReal.ofReal_lt_top
  · exact hs.nullMeasurableSet

private theorem maynardI_prodProfile_le (N : ℕ) {g : ℝ → ℝ} (hg : Measurable g)
    (hg1 : ∀ t, 0 ≤ g t ∧ g t ≤ 1) :
    maynardI N (prodProfile N g) ≤ (∫ t, g t ^ 2 ∂μ₁) ^ N := by
  have heq : (∫ x : Fin N → ℝ, ∏ i, g (x i) ^ 2 ∂Measure.pi (fun _ => μ₁)) =
      (∫ t, g t ^ 2 ∂μ₁) ^ N := by
    simpa using integral_fintype_prod_eq_pow (ι := Fin N) (μ := μ₁) (fun t => g t ^ 2)
  rw [maynardI_eq, ← heq]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ?_
    (ae_of_all _ fun x => ?_)
  · refine Integrable.of_bound
      (by fun_prop : Measurable (fun x : Fin N → ℝ => ∏ i, g (x i) ^ 2)).aestronglyMeasurable
      1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)]
    exact Finset.prod_le_one₀ (fun i _ => sq_nonneg _) fun i _ =>
      pow_le_one₀ (hg1 _).1 (hg1 _).2
  · dsimp only
    unfold prodProfile
    by_cases hx : ∑ i, x i ≤ 1
    · rw [indicator_of_mem hx, Finset.prod_pow]
    · rw [indicator_of_notMem hx, zero_pow (by decide)]
      exact Finset.prod_nonneg fun i _ => sq_nonneg _

private theorem factor_integral {c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ∫ t, factor c T t ∂μ₁ = Real.log (1 + c * T) / c := by
  rw [integral_factor_restrict hT0 hT1,
    intervalIntegral.integral_comp_add_mul (fun t : ℝ => 1 / t) hc.ne' 1]
  simp only [mul_zero, add_zero, smul_eq_mul]
  rw [integral_one_div_of_pos (by norm_num) (by positivity), div_one, inv_mul_eq_div]

private theorem factor_moment_restrict {c T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (f : ℝ → ℝ) :
    ∫ t, f t * factor c T t ^ 2 ∂μ₁ =
      ∫ t in (0 : ℝ)..T, f t * (1 / (1 + c * t)) ^ 2 := by
  have heq : (fun t => f t * factor c T t ^ 2) =
      (Icc 0 T).indicator (fun t => f t * (1 / (1 + c * t)) ^ 2) := by
    ext t
    by_cases ht : t ∈ Icc 0 T <;> simp [factor, ht]
  rw [heq, integral_indicator measurableSet_Icc]
  unfold μ₁
  rw [Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc le_rfl hT1), integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hT0]

private theorem integral_inv_sq {B : ℝ} (hB : 1 ≤ B) :
    ∫ t in (1 : ℝ)..B, (1 / t) ^ 2 = 1 - 1 / B := by
  have h0 : (0 : ℝ) ∉ uIcc 1 B := by simp [uIcc_of_le hB]
  have heq : (fun t : ℝ => (1 / t) ^ 2) = fun t => t ^ (-2 : ℤ) := by
    ext t
    simp
  rw [heq, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  norm_num
  ring

private theorem factor_sq_integral {c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ∫ t, factor c T t ^ 2 ∂μ₁ = (1 - 1 / (1 + c * T)) / c := by
  have h := factor_moment_restrict (c := c) hT0 hT1 (fun _ => 1)
  simp only [one_mul] at h
  rw [h, intervalIntegral.integral_comp_add_mul (fun t : ℝ => (1 / t) ^ 2) hc.ne' 1]
  simp only [mul_zero, add_zero, smul_eq_mul]
  rw [integral_inv_sq (by nlinarith), inv_mul_eq_div]

private theorem integrable_factor {c T : ℝ} (hc : 0 < c) : Integrable (factor c T) μ₁ := by
  refine Integrable.of_bound (measurable_factor c T).aestronglyMeasurable 1
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (factor_bounds hc t).1]
  exact (factor_bounds hc t).2

private theorem integrable_factor_sq {c T : ℝ} (hc : 0 < c) :
    Integrable (fun t => factor c T t ^ 2) μ₁ := by
  refine Integrable.of_bound ((measurable_factor c T).pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (factor_bounds hc t).1 (factor_bounds hc t).2

private theorem factor_first_moment {c T : ℝ} (hc : 0 < c) :
    ∫ t, t * factor c T t ^ 2 ∂μ₁ =
      ((∫ t, factor c T t ∂μ₁) - ∫ t, factor c T t ^ 2 ∂μ₁) / c := by
  have heq : ∀ t, t * factor c T t ^ 2 =
      (factor c T t - factor c T t ^ 2) / c := by
    intro t
    by_cases ht : t ∈ Icc 0 T
    · simp only [factor, indicator_of_mem ht]
      have hn : 1 + c * t ≠ 0 := (by nlinarith [ht.1] : 0 < 1 + c * t).ne'
      field_simp
      ring
    · simp [factor, ht]
  simp_rw [heq]
  rw [integral_div, integral_sub (integrable_factor hc) (integrable_factor_sq hc)]

private theorem factor_second_moment_le {c T : ℝ} (hc : 0 < c)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ∫ t, t ^ 2 * factor c T t ^ 2 ∂μ₁ ≤ T / c ^ 2 := by
  have heq : (∫ t, (Icc 0 T).indicator (fun _ => 1 / c ^ 2) t ∂μ₁) = T / c ^ 2 := by
    rw [integral_indicator_const _ measurableSet_Icc]
    unfold μ₁
    rw [measureReal_def, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc le_rfl hT1), Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hT0, smul_eq_mul, mul_one_div]
  rw [← heq]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((integrable_const _).indicator measurableSet_Icc) (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Icc 0 T
  · simp only [factor, indicator_of_mem ht]
    have hct : 0 ≤ c * t := mul_nonneg hc.le ht.1
    have hratio : t / (1 + c * t) ≤ 1 / c := by
      rw [div_le_div_iff₀ (by positivity) hc]
      linarith
    have hs := pow_le_pow_left₀ (div_nonneg ht.1 (by linarith : 0 ≤ 1 + c * t)) hratio 2
    convert hs using 1 <;> ring
  · simp [factor, ht]

private theorem maynardJ_prodProfile_ge {n : ℕ} (m : Fin (n + 1)) {g : ℝ → ℝ}
    (hg : Measurable g) (hg1 : ∀ t, 0 ≤ g t ∧ g t ≤ 1) {T : ℝ}
    (hsup : ∀ t, g t ≠ 0 → t ∈ Icc 0 T) :
    (∫ t, g t ∂μ₁) ^ 2 *
      (∫ y in {y : Fin n → ℝ | ∑ i, y i ≤ 1 - T}, ∏ i, g (y i) ^ 2
        ∂Measure.pi (fun _ => μ₁)) ≤ maynardJ (n + 1) m (prodProfile (n + 1) g) := by
  let s : Set (Fin n → ℝ) := {y | ∑ i, y i ≤ 1 - T}
  let K : (Fin n → ℝ) → ℝ := s.indicator
    (fun y => (∫ t, g t ∂μ₁) ^ 2 * ∏ i, g (y i) ^ 2)
  have hs : MeasurableSet s := measurableSet_le (by fun_prop) measurable_const
  have hK : Measurable K := (by fun_prop : Measurable
    (fun y : Fin n → ℝ => (∫ t, g t ∂μ₁) ^ 2 * ∏ i, g (y i) ^ 2)).indicator hs
  have heq : (∫ x, K (Fin.removeNth m x) ∂Measure.pi (fun _ => μ₁)) =
      (∫ t, g t ∂μ₁) ^ 2 * ∫ y in s, ∏ i, g (y i) ^ 2 ∂Measure.pi (fun _ => μ₁) := by
    rw [integral_comp_removeNth m hK.aestronglyMeasurable]
    change (∫ y, s.indicator (fun y => (∫ t, g t ∂μ₁) ^ 2 * ∏ i, g (y i) ^ 2) y
      ∂Measure.pi (fun _ => μ₁)) = _
    rw [integral_indicator hs, integral_const_mul]
  rw [maynardJ_eq, ← heq]
  have hF : Measurable (prodProfile (n + 1) g) := measurable_prodProfile _ hg
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) ?_ (ae_of_all _ fun x => ?_)
  · by_cases hx : Fin.removeNth m x ∈ s
    · simp only [K, indicator_of_mem hx]
      exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => sq_nonneg _)
    · simp [K, hx]
  · refine Integrable.of_bound ((stronglyMeasurable_lineIntegral m hF).pow 2).aestronglyMeasurable
      1 (ae_of_all _ fun x => ?_)
    have hn : ‖∫ t, prodProfile (n + 1) g (Function.update x m t) ∂μ₁‖ ≤ 1 := by
      simpa using norm_integral_le_of_norm_le_const (μ := μ₁)
        (f := fun t => prodProfile (n + 1) g (Function.update x m t)) (C := 1)
        (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (prodProfile_bounds _ hg1 _).1]
          exact (prodProfile_bounds _ hg1 _).2)
    simpa [Real.norm_eq_abs, abs_pow] using pow_le_one₀ (norm_nonneg _) hn (n := 2)
  · dsimp only
    change K (Fin.removeNth m x) ≤ _
    by_cases hx : Fin.removeNth m x ∈ s
    · rw [show K (Fin.removeNth m x) = (∫ t, g t ∂μ₁) ^ 2 *
          ∏ i, g (Fin.removeNth m x i) ^ 2 from indicator_of_mem hx _]
      have hline := integral_prodProfile_insertNth m hsup hx
      simp only [Fin.insertNth_removeNth] at hline
      rw [hline, mul_pow, Finset.prod_pow]
    · rw [show K (Fin.removeNth m x) = 0 from indicator_of_notMem hx _]
      exact sq_nonneg _

private theorem lt_maynardM_of_prodProfile (n : ℕ) {g : ℝ → ℝ} (hg : Measurable g)
    (hg1 : ∀ t, 0 ≤ g t ∧ g t ≤ 1) {T : ℝ}
    (hsup : ∀ t, g t ≠ 0 → t ∈ Icc 0 T) {u v p r : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hr : 0 ≤ r)
    (hu_eq : ∫ t, g t ∂μ₁ = u) (hv_eq : ∫ t, g t ^ 2 ∂μ₁ = v)
    (hp_eq : ∫ y in {y : Fin n → ℝ | ∑ i, y i ≤ 1 - T}, ∏ i, g (y i) ^ 2
      ∂Measure.pi (fun _ => μ₁) = v ^ n * p)
    (hbound : r * v < (n + 1) * u ^ 2 * p) : r < maynardM (n + 1) := by
  let F := prodProfile (n + 1) g
  have hFm : Measurable F := measurable_prodProfile _ hg
  have hF1 : ∀ x, |F x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (prodProfile_bounds _ hg1 x).1]
    exact (prodProfile_bounds _ hg1 x).2
  have hJ (m : Fin (n + 1)) : u ^ 2 * (v ^ n * p) ≤ maynardJ (n + 1) m F := by
    simpa [hu_eq, hp_eq] using maynardJ_prodProfile_ge m hg hg1 hsup
  have hJpos (m : Fin (n + 1)) : 0 < maynardJ (n + 1) m F :=
    lt_of_lt_of_le (by positivity) (hJ m)
  have hIpos : 0 < maynardI (n + 1) F :=
    (hJpos 0).trans_le (maynardJ_le_maynardI 0 hFm hF1)
  have hI : maynardI (n + 1) F ≤ v ^ (n + 1) := by
    simpa [hv_eq] using maynardI_prodProfile_le (n + 1) hg hg1
  have hprof : IsMaynardProfile (n + 1) F :=
    ⟨hFm, ⟨1, hF1⟩, fun x hx => prodProfile_support _ hsup hx,
      hIpos.ne', fun m => (hJpos m).ne'⟩
  have hsum : (n + 1) * (u ^ 2 * (v ^ n * p)) ≤ ∑ m, maynardJ (n + 1) m F := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun m _ => hJ m)
  have hbound' := mul_lt_mul_of_pos_right hbound (pow_pos hv n)
  have hratio : r < maynardRatio (n + 1) F := by
    unfold maynardRatio
    rw [lt_div_iff₀ hIpos]
    have hmul := mul_le_mul_of_nonneg_left hI hr
    rw [pow_succ] at hmul
    nlinarith [hbound']
  exact hratio.trans_le (le_csSup (bddAbove_maynardRatio n) ⟨F, hprof, rfl⟩)

private noncomputable abbrev factorMeasure (c T v : ℝ) : Measure ℝ :=
  μ₁.withDensity (fun t => ENNReal.ofReal (factor c T t ^ 2 / v))

private theorem factorMeasure_probability {c T v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hv_eq : ∫ t, factor c T t ^ 2 ∂μ₁ = v) : IsProbabilityMeasure (factorMeasure c T v) := by
  apply probability_density (fun t => div_nonneg (sq_nonneg _) hv.le)
    ((integrable_factor_sq hc).div_const v)
  rw [integral_div, hv_eq, div_self hv.ne']

private theorem factorMeasure_memLp {c T v : ℝ}
    [IsProbabilityMeasure (factorMeasure c T v)] :
    MemLp (id : ℝ → ℝ) 2 (factorMeasure c T v) := by
  have hm : Measurable (fun t => factor c T t ^ 2 / v) :=
    ((measurable_factor c T).pow_const 2).div_const v
  refine memLp_of_bounded (density_support (T := T) hm fun t ht => ?_) (by fun_prop) 2
  apply factor_support (c := c)
  intro h
  exact ht (by simp [h])

private theorem factorMeasure_mean {c T u v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hu_eq : ∫ t, factor c T t ∂μ₁ = u) (hv_eq : ∫ t, factor c T t ^ 2 ∂μ₁ = v) :
    ∫ t, t ∂factorMeasure c T v = (u - v) / (c * v) := by
  have hm : Measurable (fun t => factor c T t ^ 2 / v) :=
    ((measurable_factor c T).pow_const 2).div_const v
  rw [integral_density hm (fun t => div_nonneg (sq_nonneg _) hv.le)]
  simp_rw [div_mul_eq_mul_div, mul_comm (factor c T _ ^ 2)]
  rw [integral_div, factor_first_moment hc, hu_eq, hv_eq, div_div]

private theorem factorMeasure_variance_le {c T v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) [IsProbabilityMeasure (factorMeasure c T v)] :
    ProbabilityTheory.variance id (factorMeasure c T v) ≤ T / (c ^ 2 * v) := by
  refine (ProbabilityTheory.variance_le_expectation_sq (by fun_prop)).trans ?_
  have hm : Measurable (fun t => factor c T t ^ 2 / v) :=
    ((measurable_factor c T).pow_const 2).div_const v
  rw [integral_density hm (fun t => div_nonneg (sq_nonneg _) hv.le)]
  simp only [Pi.pow_apply, id_eq]
  simp_rw [div_mul_eq_mul_div, mul_comm (factor c T _ ^ 2)]
  rw [integral_div, ← div_div]
  exact div_le_div_of_nonneg_right (factor_second_moment_le hc hT0 hT1) hv.le

private theorem parameters (n : ℕ) {L a : ℝ} (hL : 16 ≤ L)
    (ha0 : L / 2 ≤ a) (ha1 : a ≤ L) (hk : 8 * L ^ 3 ≤ n + 1) :
    let k : ℝ := n + 1
    let b := k / L ^ 2
    let c := a * k
    let T := (b - 1) / c
    let u := 1 / k
    let v := (1 - 1 / b) / c
    0 < c ∧ 0 < T ∧ T ≤ 1 ∧ 0 < u ∧ 0 < v ∧ 0 ≤ a - 2 ∧
      1 / (2 * a) ≤ 1 - T - n * ((u - v) / (c * v)) ∧
      T / (c ^ 2 * v) = b / c ^ 2 ∧
      (a - 2) * v < k * u ^ 2 * (1 - 4 / L ^ 2) := by
  dsimp only
  let k : ℝ := n + 1
  let b := k / L ^ 2
  let c := a * k
  let T := (b - 1) / c
  let u := 1 / k
  let v := (1 - 1 / b) / c
  change 0 < c ∧ 0 < T ∧ T ≤ 1 ∧ 0 < u ∧ 0 < v ∧ 0 ≤ a - 2 ∧
    1 / (2 * a) ≤ 1 - T - n * ((u - v) / (c * v)) ∧
    T / (c ^ 2 * v) = b / c ^ 2 ∧
    (a - 2) * v < k * u ^ 2 * (1 - 4 / L ^ 2)
  have hL0 : 0 < L := by linarith
  have ha : 0 < a := by linarith
  have hk0 : 0 < k := by dsimp [k]; positivity
  have hc : 0 < c := mul_pos ha hk0
  have hb : 8 * L ≤ b := by
    dsimp [b]
    rw [le_div_iff₀ (sq_pos_of_pos hL0)]
    nlinarith [hk]
  have hb1 : 1 < b := by linarith
  have hT : 0 < T := div_pos (sub_pos.mpr hb1) hc
  have hu : 0 < u := one_div_pos.mpr hk0
  have hv : 0 < v := div_pos (sub_pos.mpr ((div_lt_one (by linarith : 0 < b)).mpr hb1)) hc
  have hTsmall : T ≤ 1 / (a * L ^ 2) := by
    dsimp [T, b, c]
    apply (div_le_div_iff₀ (mul_pos ha hk0) (mul_pos ha (sq_pos_of_pos hL0))).mpr
    dsimp [k] at hk0 ⊢
    field_simp
    nlinarith
  have hTs : T ≤ 1 := hTsmall.trans ((div_le_one (by positivity)).mpr (by nlinarith))
  have hfrac : 1 / (b - 1) ≤ 1 / (4 * a) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hLs : 1 / L ^ 2 ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hmean : k * ((u - v) / (c * v)) = 1 - 1 / a + 1 / (b - 1) := by
    dsimp [u, v, c]
    field_simp; ring
  have hm0 : 0 ≤ (u - v) / (c * v) := by
    apply nonneg_of_mul_nonneg_left ?_ hk0
    rw [mul_comm, hmean]
    have hi : 1 / a ≤ 1 := (div_le_one ha).mpr (by linarith)
    have := one_div_nonneg.mpr (sub_nonneg.mpr hb1.le)
    linarith
  have hn : (n : ℝ) ≤ k := by dsimp [k]; linarith
  have hnm := mul_le_mul_of_nonneg_right hn hm0
  rw [hmean] at hnm
  have hgap : 1 / (2 * a) ≤ 1 - T - n * ((u - v) / (c * v)) := by
    have hTs' : a * T ≤ 1 / L ^ 2 := by
      have := mul_le_mul_of_nonneg_left hTsmall ha.le
      field_simp at this ⊢
      nlinarith
    have hf' : a / (b - 1) ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hfrac ha.le
      field_simp at this ⊢
      nlinarith
    have hnm' : a * (n * ((u - v) / (c * v))) ≤ a - 1 + a / (b - 1) := by
      convert mul_le_mul_of_nonneg_left hnm ha.le using 1; field_simp
    apply (div_le_iff₀ (by positivity : 0 < 2 * a)).mpr
    nlinarith only [hnm', hTs', hf', hLs]
  have hvar : T / (c ^ 2 * v) = b / c ^ 2 := by
    dsimp [T, v]
    field_simp
  have hq : k * u ^ 2 = (a * b / (b - 1)) * v := by
    dsimp [u, v, c]
    field_simp
  have hp : 0 < 1 - 4 / L ^ 2 := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 4)
      (by nlinarith : (4 : ℝ) ≤ L ^ 2)
    have hstrict : 4 / L ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    linarith
  have hab : a ≤ a * b / (b - 1) := by
    rw [le_div_iff₀ (sub_pos.mpr hb1)]
    nlinarith
  have hsmall : a - 2 < a * (1 - 4 / L ^ 2) := by
    have hfour : 4 * a / L ^ 2 < 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hL0)]
      nlinarith only [hL, ha1]
    calc a - 2 < a - 4 * a / L ^ 2 := sub_lt_sub_left hfour a
      _ = a * (1 - 4 / L ^ 2) := by ring
  refine ⟨hc, hT, hTs, hu, hv, by linarith, hgap, hvar, ?_⟩
  rw [hq]
  have h := hsmall.trans_le (mul_le_mul_of_nonneg_right hab hp.le)
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_lt_mul_of_pos_right h hv

private theorem log_sub_lt_of_parameters (n : ℕ) {L a : ℝ} (hL : 16 ≤ L)
    (ha0 : L / 2 ≤ a) (ha1 : a ≤ L) (hk : 8 * L ^ 3 ≤ n + 1)
    (hlog : Real.log ((n + 1) / L ^ 2) = a) : a - 2 < maynardM (n + 1) := by
  let k : ℝ := n + 1
  let b := k / L ^ 2
  let c := a * k
  let T := (b - 1) / c
  let u := 1 / k
  let v := (1 - 1 / b) / c
  obtain ⟨hc, hT, hT1, hu, hv, hr, hgap, hvar, hbound⟩ := parameters n hL ha0 ha1 hk
  change 0 < c at hc
  change 0 < T at hT
  change T ≤ 1 at hT1
  change 0 < u at hu
  change 0 < v at hv
  change 1 / (2 * a) ≤ 1 - T - n * ((u - v) / (c * v)) at hgap
  change T / (c ^ 2 * v) = b / c ^ 2 at hvar
  change (a - 2) * v < k * u ^ 2 * (1 - 4 / L ^ 2) at hbound
  have ha : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  have hk0 : 0 < k := by dsimp [k]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hCT : 1 + c * T = b := by dsimp [T]; field_simp; ring
  have hu_eq : ∫ t, factor c T t ∂μ₁ = u := by
    rw [factor_integral hc hT.le hT1, hCT, hlog]
    dsimp [u, c]
    field_simp
  have hv_eq : ∫ t, factor c T t ^ 2 ∂μ₁ = v := by
    rw [factor_sq_integral hc hT.le hT1, hCT]
  let ν := factorMeasure c T v
  let := factorMeasure_probability hc hv hv_eq
  have hν : MemLp (id : ℝ → ℝ) 2 ν := factorMeasure_memLp
  have hmean : ∫ t, t ∂ν = (u - v) / (c * v) := factorMeasure_mean hc hv hu_eq hv_eq
  let d := 1 - T - n * ∫ t, t ∂ν
  have hd : 1 / (2 * a) ≤ d := by simpa [d, hmean] using hgap
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hvariance : ProbabilityTheory.variance id ν ≤ b / c ^ 2 := by
    rw [← hvar]
    exact factorMeasure_variance_le hc hv hT.le hT1
  have hnum : n * ProbabilityTheory.variance id ν ≤ k * b / c ^ 2 := by
    calc n * ProbabilityTheory.variance id ν ≤ n * (b / c ^ 2) :=
        mul_le_mul_of_nonneg_left hvariance (Nat.cast_nonneg _)
      _ ≤ k * (b / c ^ 2) := mul_le_mul_of_nonneg_right (by dsimp [k]; linarith) (by positivity)
      _ = k * b / c ^ 2 := by ring
  have hden : (1 / (2 * a)) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  have herr : n * ProbabilityTheory.variance id ν / d ^ 2 ≤ 4 / L ^ 2 := by
    calc n * ProbabilityTheory.variance id ν / d ^ 2 ≤
        (k * b / c ^ 2) / (1 / (2 * a)) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 4 / L ^ 2 := by dsimp [b, c]; field_simp; ring
  let p := (Measure.pi (fun _ : Fin n => ν)).real {y | ∑ i, y i ≤ 1 - T}
  have hpbound : 1 - 4 / L ^ 2 ≤ p := by
    have hm := simplex_mass n ν hν T hd0
    change 1 - n * ProbabilityTheory.variance id ν / d ^ 2 ≤ p at hm
    linarith
  have hp : 0 < p := lt_of_lt_of_le (by
    have hq : 4 / L ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hL0)).mpr (by nlinarith)
    linarith) hpbound
  have hp_eq : ∫ y in {y : Fin n → ℝ | ∑ i, y i ≤ 1 - T}, ∏ i, factor c T (y i) ^ 2
      ∂Measure.pi (fun _ => μ₁) = v ^ n * p :=
    weighted_mass n (measurable_factor c T) (factor_bounds hc) hv hv_eq _
      (measurableSet_le (by fun_prop) measurable_const)
  apply lt_maynardM_of_prodProfile n (measurable_factor c T) (factor_bounds hc)
    (fun _ ht => factor_support ht) hu hv hp hr hu_eq hv_eq hp_eq
  exact hbound.trans_le (mul_le_mul_of_nonneg_left hpbound (by positivity))

/-- **Growth of `M_k`.** For all sufficiently large `k`,
`M_k > log k - 2 log log k - 2` (Maynard, *Small gaps between primes*, arXiv:1311.4600v3,
Proposition 4.3(3)). -/
theorem eventually_log_sub_lt_maynardM :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      Real.log k - 2 * Real.log (Real.log k) - 2 < maynardM k := by
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun k : ℕ => Real.log (Real.log k) / Real.log k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlog
  have hcube : Tendsto (fun k : ℕ => Real.log k ^ 3 / k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [hlog.eventually (eventually_ge_atTop 16),
    hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hcube.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    eventually_ge_atTop 1] with k hL hratio hcube hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.cast_succ] at hL hratio hcube ⊢
  let L := Real.log (n + 1)
  let a := L - 2 * Real.log L
  have hL0 : 0 < L := by change 0 < Real.log (n + 1); linarith
  have hk0 : (0 : ℝ) < n + 1 := by positivity
  have ha0 : L / 2 ≤ a := by
    change Real.log L / L < 1 / 4 at hratio
    rw [div_lt_iff₀ hL0] at hratio
    dsimp [a]
    linarith
  have ha1 : a ≤ L := by
    have hLp : 0 ≤ Real.log L := Real.log_nonneg (by change 1 ≤ Real.log (n + 1); linarith)
    dsimp [a]
    linarith
  have hk' : 8 * L ^ 3 ≤ n + 1 := by
    change L ^ 3 / (n + 1) < 1 / 8 at hcube
    rw [div_lt_iff₀ hk0] at hcube
    linarith
  have hlog' : Real.log ((n + 1) / L ^ 2) = a := by
    rw [Real.log_div (by positivity) (ne_of_gt (sq_pos_of_pos hL0)), Real.log_pow]
    rfl
  exact log_sub_lt_of_parameters n hL ha0 ha1 hk' hlog'

end WantedExt.NumberTheory.MaynardVariationalBounds
