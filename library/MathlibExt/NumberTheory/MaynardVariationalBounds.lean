/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.OpenCornerSimplex
public import MathlibExt.Analysis.SquaredEuclideanNorm
public import MathlibExt.NumberTheory.GPYMaynardSieveReduction
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import MathlibExt.Probability.Distributions.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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
open MathlibExt.Analysis.Convex (openCornerSimplex)
open scoped ENNReal

namespace WantedExt.NumberTheory.MaynardVariationalBounds

/-- The profile `∏ xᵢ^(-2/5) (1 - ∑ xᵢ)^s` on the open simplex, extended by zero. -/
private noncomputable def powFn {N : ℕ} (s : ℝ) : (Fin N → ℝ) → ℝ :=
  (openCornerSimplex N).indicator fun x => (∏ i, x i ^ (-(2 / 5 : ℝ))) * (1 - ∑ i, x i) ^ s

/-- The unbounded test function `∏ xᵢ^(-2/5) (1 - ∑ xᵢ)` on the open simplex. -/
private noncomputable abbrev testFn {N : ℕ} : (Fin N → ℝ) → ℝ := powFn 1

/-- Dirichlet parameters `(1/5, …, 1/5, a)`. -/
private noncomputable def dirParam (N : ℕ) (a : ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun _ => (1 / 5 : ℝ)) a

private theorem dirParam_pos (N : ℕ) {a : ℝ} (ha : 0 < a) (i : Fin (N + 1)) :
    0 < dirParam N a i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [dirParam] using ha
  · simp [dirParam]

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

private theorem powFn_nonneg {N : ℕ} (s : ℝ) (x : Fin N → ℝ) : 0 ≤ powFn s x :=
  indicator_nonneg (fun _ (h : _ ∈ openCornerSimplex N) => mul_nonneg
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (h.1 i).le _)
    (Real.rpow_nonneg (sub_nonneg.mpr h.2.le) _)) x

private theorem measurable_powFn (N : ℕ) (s : ℝ) : Measurable (powFn (N := N) s) :=
  Measurable.indicator (by fun_prop) (measurableSet_cornerSimplex N)

/-- For positive parameters `α`, the Dirichlet density is integrable with integral
`multiBeta α`. -/
private theorem integrable_and_integral_dirichletDensity {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα : ∀ i, 0 < α i) :
    Integrable (fun x => (dirichletDensity α x).toReal) ∧
      ∫ x, (dirichletDensity α x).toReal = multiBeta α := by
  have hmass := lintegral_dirichletDensity hα
  have hm : AEMeasurable (dirichletDensity α) volume := (measurable_dirichletDensity α).aemeasurable
  have hfin : ∫⁻ x, dirichletDensity α x ≠ ∞ := hmass ▸ ENNReal.ofReal_ne_top
  refine ⟨integrable_toReal_of_lintegral_ne_top hm hfin, ?_⟩
  rw [integral_toReal hm (ae_lt_top' hm hfin), hmass,
    ENNReal.toReal_ofReal (multiBeta_pos hα n.succ_ne_zero).le]

/-- If `0 < a` and `a = 2 s + 1`, then `powFn s ^ 2` is the Dirichlet density with parameters
`(1/5, …, 1/5, a)`: it is integrable on `ℝᴺ`, and its integral over the cube `[0, 1]ᴺ` is
`multiBeta (dirParam N a)`. -/
private theorem integrable_and_setIntegral_powFn_sq (N : ℕ) {s a : ℝ} (ha : 0 < a)
    (has : a = 2 * s + 1) :
    Integrable (fun x : Fin N → ℝ => powFn s x ^ 2) ∧
      ∫ x in Icc (0 : Fin N → ℝ) 1, powFn s x ^ 2 = multiBeta (dirParam N a) := by
  have h1 (x : Fin N → ℝ) : powFn s x ^ 2 = (dirichletDensity (dirParam N a) x).toReal := by
    by_cases h : (∀ i, 0 < x i) ∧ ∑ i, x i < 1
    · have hs : 0 ≤ 1 - ∑ i, x i := sub_nonneg.mpr h.2.le
      rw [powFn, indicator_of_mem (show x ∈ openCornerSimplex N from h), dirichletDensity,
        ite_eq_left h, ENNReal.toReal_ofReal (mul_nonneg (Finset.prod_nonneg fun i _ =>
          Real.rpow_nonneg (h.1 i).le _) (Real.rpow_nonneg hs _)), mul_pow, ← Finset.prod_pow,
        ← Real.rpow_mul_natCast hs]
      simp only [dirParam, Fin.snoc_castSucc, Fin.snoc_last, has]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.rpow_mul_natCast (h.1 i).le]
        norm_num
      · congr 1
        push_cast
        ring
    · simp [powFn, indicator_of_notMem (show x ∉ openCornerSimplex N from h), dirichletDensity, h]
  have h2 := integrable_and_integral_dirichletDensity (dirParam_pos N ha)
  simp_rw [← h1] at h2
  refine ⟨h2.1, (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).trans h2.2⟩
  rw [powFn, indicator_of_notMem fun h => hx (mem_Icc_of_simplex h), zero_pow two_ne_zero]


/-- The profile of the inner integral: `∏ yⱼ^(-2/5) (1 - ∑ yⱼ)^(8/5)` on the open simplex. -/
private noncomputable abbrev psi {n : ℕ} : (Fin n → ℝ) → ℝ := powFn (8 / 5)

private theorem insertNth_mem_openCornerSimplex {n : ℕ} (m : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    Fin.insertNth m t y ∈ openCornerSimplex (n + 1) ↔
      t ∈ Ioo 0 (1 - ∑ j, y j) ∧ y ∈ openCornerSimplex n := by
  simp only [openCornerSimplex, mem_ofPred_eq, Fin.forall_iff_succAbove m,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ m, mem_Ioo]
  constructor
  · rintro ⟨⟨ht, hy⟩, hsum⟩
    exact ⟨⟨ht, by linarith⟩, hy, by linarith⟩
  · rintro ⟨⟨ht, hsum⟩, hy, _⟩
    exact ⟨⟨ht, hy⟩, by linarith⟩

/-- A profile supported on the open simplex vanishes on the line in the direction `m` through a
point `y` outside the open simplex of the other coordinates. -/
private theorem indicator_insertNth_of_notMem {n : ℕ} (m : Fin (n + 1))
    (G : (Fin (n + 1) → ℝ) → ℝ) {y : Fin n → ℝ} (hy : y ∉ openCornerSimplex n) (t : ℝ) :
    (openCornerSimplex (n + 1)).indicator G (Fin.insertNth m t y) = 0 :=
  indicator_of_notMem (fun h => hy ((insertNth_mem_openCornerSimplex m t y).mp h).2) _

/-- **Line integrals of a profile supported on the open simplex.** Let `y` lie in the open simplex,
with slack `w = 1 - ∑ yⱼ`. If `G (insertNth m t y) = P t` for `0 < t < w` and `P` is integrable on
`[0, w]`, then the extension by zero of `G` is integrable on `[0, 1]` along the line through `y`,
with integral `∫₀ʷ P`. -/
private theorem intervalIntegral_indicator_insertNth {n : ℕ} (m : Fin (n + 1))
    {G : (Fin (n + 1) → ℝ) → ℝ} {y : Fin n → ℝ} (hy : y ∈ openCornerSimplex n) {P : ℝ → ℝ}
    (hP : IntervalIntegrable P volume 0 (1 - ∑ j, y j))
    (hG : ∀ t ∈ Ioo 0 (1 - ∑ j, y j), G (Fin.insertNth m t y) = P t) :
    IntervalIntegrable (fun t => (openCornerSimplex (n + 1)).indicator G (Fin.insertNth m t y))
        volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, (openCornerSimplex (n + 1)).indicator G (Fin.insertNth m t y) =
        ∫ t in (0 : ℝ)..(1 - ∑ j, y j), P t := by
  have hw₀ : 0 ≤ 1 - ∑ j, y j := sub_nonneg.mpr hy.2.le
  have hw₁ : 1 - ∑ j, y j ≤ 1 := sub_le_self _ (Finset.sum_nonneg fun j _ => (hy.1 j).le)
  have he : (fun t => (openCornerSimplex (n + 1)).indicator G (Fin.insertNth m t y)) =
      (Ioo 0 (1 - ∑ j, y j)).indicator P := by
    funext t
    by_cases ht : t ∈ Ioo 0 (1 - ∑ j, y j)
    · rw [indicator_of_mem ((insertNth_mem_openCornerSimplex m t y).mpr ⟨ht, hy⟩),
        indicator_of_mem ht, hG t ht]
    · rw [indicator_of_notMem fun h => ht ((insertNth_mem_openCornerSimplex m t y).mp h).1,
        indicator_of_notMem ht]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hw₀] at hP
  rw [he, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hw₀,
    setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hw₁)),
    integral_Ioc_eq_integral_Ioo]
  exact ⟨((integrable_indicator_iff measurableSet_Ioo).mpr hP).intervalIntegrable, rfl⟩

/-- The line integral of the test function: for `y` in the open simplex,
`∫₀¹ testFn (insertNth m t y) dt = (25/24) ∏ yⱼ^(-2/5) (1 - ∑ yⱼ)^(8/5)`. -/
private theorem integral_testFn_insertNth {n : ℕ} (m : Fin (n + 1)) (y : Fin n → ℝ) :
    IntervalIntegrable (fun t => testFn (Fin.insertNth m t y)) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, testFn (Fin.insertNth m t y) = 25 / 24 * psi y := by
  by_cases hy : y ∈ openCornerSimplex n
  · set c := ∏ j, y j ^ (-(2 / 5 : ℝ)) with hc
    have hw : 0 < 1 - ∑ j, y j := sub_pos.mpr hy.2
    have hi {r : ℝ} (hr : -1 < r) : IntervalIntegrable (fun t : ℝ => t ^ r) volume 0
      (1 - ∑ j, y j) := intervalIntegral.intervalIntegrable_rpow' hr
    have hi₁ := (hi (r := -(2 / 5)) (by norm_num)).const_mul (1 - ∑ j, y j)
    have hi₂ := hi (r := 3 / 5) (by norm_num)
    obtain ⟨h₁, h₂⟩ := intervalIntegral_indicator_insertNth m
      (G := fun x => (∏ i, x i ^ (-(2 / 5 : ℝ))) * (1 - ∑ i, x i) ^ (1 : ℝ)) hy
      ((hi₁.sub hi₂).const_mul c) fun t ht => by
        rw [show (3 / 5 : ℝ) = -(2 / 5) + 1 by norm_num, Real.rpow_add_one ht.1.ne', Real.rpow_one]
        simp only [Fin.sum_univ_succAbove _ m, Fin.prod_univ_succAbove _ m,
          Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ← hc]
        ring
    refine ⟨h₁, h₂.trans ?_⟩
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi₁ hi₂,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      integral_rpow (Or.inl (by norm_num)), psi, powFn, indicator_of_mem hy, ← hc,
      Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
      show (8 / 5 : ℝ) = 3 / 5 + 1 by norm_num, show (-(2 / 5) + 1 : ℝ) = 3 / 5 by norm_num,
      Real.rpow_add_one hw.ne']
    ring
  · simp only [testFn, psi, powFn, indicator_insertNth_of_notMem m _ hy, indicator_of_notMem hy]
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
  have h := variance_nonneg f μ₁
  rw [variance_eq_sub (.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC))] at h
  exact sub_nonneg.mp h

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

/-- **`J_k^{(m)}(F) ≤ I_k(F)`** for bounded measurable `F` (Cauchy–Schwarz in the `m`-th
coordinate, then Fubini). -/
private theorem maynardJ_le_maynardI {n : ℕ} (m : Fin (n + 1)) {F : (Fin (n + 1) → ℝ) → ℝ}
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

/-- Let `k = n + 1`. If a bounded measurable profile `F` vanishes off the simplex,
`J_k^{(m)}(F) > 0` for every `m`, and `r I_k(F) < ∑ₘ J_k^{(m)}(F)`, then `r < M_k`. -/
private theorem lt_maynardM_of_mul_lt_sum {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ x, |F x| ≤ C) (hsup : ∀ x ∉ maynardSimplex (n + 1), F x = 0)
    (hJ : ∀ m, 0 < maynardJ (n + 1) m F) {r : ℝ}
    (hr : r * maynardI (n + 1) F < ∑ m, maynardJ (n + 1) m F) : r < maynardM (n + 1) := by
  have hI := (hJ 0).trans_le (maynardJ_le_maynardI 0 hF hC)
  exact ((lt_div_iff₀ hI).mpr hr).trans_le (le_csSup (bddAbove_maynardRatio n)
    ⟨F, ⟨hF, ⟨C, hC⟩, hsup, hI.ne', fun m => (hJ m).ne'⟩, rfl⟩)
/-! ### `J_k^{(m)}` of the test function -/


private theorem lineIntegral_testFn {n : ℕ} (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    ∫ t, testFn (Function.update x m t) ∂μ₁ = 25 / 24 * psi (Fin.removeNth m x) := by
  rw [← intervalIntegral_eq_μ₁, ← (integral_testFn_insertNth m (Fin.removeNth m x)).2]
  simp only [Fin.insertNth_removeNth]

private theorem maynardJ_testFn {n : ℕ} (m : Fin (n + 1)) :
    maynardJ (n + 1) m testFn = 625 / 576 * multiBeta (dirParam n (21 / 5)) := by
  rw [maynardJ_eq]
  simp_rw [lineIntegral_testFn]
  refine (integral_comp_removeNth m (K := fun y => (25 / 24 * psi y) ^ 2)
    (((measurable_powFn n _).const_mul _).pow_const 2).aestronglyMeasurable).trans ?_
  simp_rw [mul_pow]
  rw [integral_const_mul, ← restrict_Icc_eq_pi,
    (integrable_and_setIntegral_powFn_sq n (a := 21 / 5) (by norm_num) (by norm_num)).2]
  norm_num

/-! ### Truncations of the test function -/

/-- The truncation `min (testFn x) M`, a bounded admissible profile. -/
private noncomputable def truncFn {N : ℕ} (M : ℕ) (x : Fin N → ℝ) : ℝ := min (testFn x) M

private theorem measurable_truncFn (N M : ℕ) : Measurable (truncFn (N := N) M) :=
  (measurable_powFn N 1).min measurable_const

private theorem truncFn_nonneg {N : ℕ} (M : ℕ) (x : Fin N → ℝ) : 0 ≤ truncFn M x :=
  le_min (powFn_nonneg 1 x) (Nat.cast_nonneg M)

private theorem truncFn_le {N : ℕ} (M : ℕ) (x : Fin N → ℝ) : truncFn M x ≤ testFn x :=
  min_le_left _ _

private theorem abs_truncFn_le {N : ℕ} (M : ℕ) (x : Fin N → ℝ) : |truncFn M x| ≤ M := by
  rw [abs_of_nonneg (truncFn_nonneg M x)]
  exact min_le_right _ _

private theorem truncFn_eq_zero {N : ℕ} (M : ℕ) {x : Fin N → ℝ} (hx : x ∉ maynardSimplex N) :
    truncFn M x = 0 := by
  have h : x ∉ openCornerSimplex N := fun h => hx ⟨fun i => (h.1 i).le, h.2.le⟩
  simp [truncFn, powFn, indicator_of_notMem h]

private theorem tendsto_truncFn {N : ℕ} (x : Fin N → ℝ) :
    Tendsto (fun M : ℕ => truncFn M x) atTop (𝓝 (testFn x)) := by
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_ge_atTop ⌈testFn x⌉₊] with M hM
  exact min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hM))

private theorem maynardI_truncFn_le (N M : ℕ) : maynardI N (truncFn M) ≤ maynardI N testFn := by
  unfold maynardI
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    (integrable_and_setIntegral_powFn_sq N three_pos (by norm_num)).1.integrableOn
    (ae_of_all _ fun x => ?_)
  exact pow_le_pow_left₀ (truncFn_nonneg M x) (truncFn_le M x) 2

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
      (((measurable_powFn n _).const_mul _).pow_const 2).aestronglyMeasurable).mpr ?_
    simp_rw [mul_pow, ← restrict_Icc_eq_pi]
    exact (integrable_and_setIntegral_powFn_sq n (a := 21 / 5) (by norm_num)
      (by norm_num)).1.integrableOn.const_mul _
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
  have hI : maynardI 105 testFn = Ival :=
    (integrable_and_setIntegral_powFn_sq 105 three_pos (by norm_num)).2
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
  exact lt_maynardM_of_mul_lt_sum (n := 104) (measurable_truncFn _ M) (abs_truncFn_le M)
    (fun x hx => truncFn_eq_zero M hx) hM2 (by linarith)


/-- The open simplex used in the Dirichlet integral. -/
abbrev openSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  MathlibExt.Analysis.Convex.openCornerSimplex n

/-- The simplex slack `1 - ∑ xᵢ`. -/
noncomputable def slack {n : ℕ} (x : Fin n → ℝ) : ℝ := 1 - ∑ i, x i

/-- The second power sum `∑ xᵢ²`. -/
noncomputable abbrev sumSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  MathlibExt.Probability.Statistics.HighDimensional.sqL2norm x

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
  have hsum : ∑ i, α i = (((∑ i, a i) + b + n : ℕ) : ℝ) + 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [α, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_sum]
    ring
  have h := integrable_and_integral_dirichletDensity hα
  simp_rw [← hrepr] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [multiBeta, hsum, Fin.prod_univ_castSucc]
  simp only [α, Fin.snoc_castSucc, Fin.snoc_last, Real.Gamma_nat_eq_factorial]


/-- Moment integrands for powers of the slack and second power sum. -/
private noncomputable def simplexMoment {n : ℕ} (b p : ℕ) : (Fin n → ℝ) → ℝ :=
  (openSimplex n).indicator fun x => slack x ^ b * sumSq x ^ p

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
          prod_single_pow, sumSq, MathlibExt.Probability.Statistics.HighDimensional.sqL2norm,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · simp [simplexMoment, simplexMonomial, indicator_of_notMem hx]
    rw [he]
    have hi (i : Fin n) := (simplexMonomial_integral (a i) b).1
    refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
    rw [integral_finsetSum _ fun i _ => hi i]
    simp_rw [(simplexMonomial_integral _ b).2, a, Fintype.sum_pi_single', prod_single_factorial]
    have hn : 2 + b + n = n + b + 2 := by omega
    simp only [hn, show (2 : ℕ).factorial = 2 by decide, momentCoeff, Nat.cast_mul,
      Nat.cast_ofNat, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · let a (i j : Fin n) : Fin n → ℕ := Pi.single i 2 + Pi.single j 2
    have he : simplexMoment (n := n) b 2 = fun x => ∑ i, ∑ j, simplexMonomial (a i j) b x := by
      funext x
      by_cases hx : x ∈ openSimplex n
      · simp only [simplexMoment, simplexMonomial, indicator_of_mem hx, sumSq,
          MathlibExt.Probability.Statistics.HighDimensional.sqL2norm, pow_two,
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
noncomputable def fivePolynomial (w q : ℝ) : ℝ :=
  w * q + (7 / 10) * w ^ 2 + q / 14 - (3 / 14) * w

/-- Maynard's polynomial extended by zero off the open simplex. -/
noncomputable def fiveProfile {n : ℕ} : (Fin n → ℝ) → ℝ :=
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

private theorem integral_fiveProfile_insertNth {n : ℕ} (m : Fin (n + 1)) (y : Fin n → ℝ) :
    (∫ t in (0 : ℝ)..1, fiveProfile (Fin.insertNth m t y)) = fiveMarginal y := by
  by_cases hy : y ∈ openSimplex n
  · let P (t : ℝ) := fivePolynomial (slack y - t) (sumSq y + t ^ 2)
    have hP : Continuous P := by
      unfold P fivePolynomial
      fun_prop
    refine (intervalIntegral_indicator_insertNth m hy (hP.intervalIntegrable _ _)
      fun t _ => ?_).2.trans ?_
    · simp only [P, slack, sumSq, MathlibExt.Probability.Statistics.HighDimensional.sqL2norm,
        Fin.sum_univ_succAbove _ m, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      congr 1 <;> ring
    · rw [fiveMarginal, indicator_of_mem hy]
      exact integral_fivePolynomial (slack y) (sumSq y)
  · simp [fiveProfile, indicator_insertNth_of_notMem m _ hy, fiveMarginal, indicator_of_notMem hy]

private theorem setIntegral_openSimplex_sq {n : ℕ} (P : (Fin n → ℝ) → ℝ) :
    ∫ x in Icc (0 : Fin n → ℝ) 1, ((openSimplex n).indicator P x) ^ 2 =
      ∫ x, ((openSimplex n).indicator P x) ^ 2 := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [indicator_of_notMem (fun h => hx (mem_Icc_of_simplex h)), zero_pow (by decide)]

/-- Maynard's functional `I₅` of `fiveProfile` is `29509 / 1222452000`. -/
theorem maynardI_fiveProfile : maynardI 5 fiveProfile = 29509 / 1222452000 := by
  let terms : Fin 4 → ℝ × ℕ × Fin 2 := ![(1, 1, 1), (7 / 10, 2, 0), (1 / 14, 0, 1), (-3 / 14, 1, 0)]
  have hp (w q : ℝ) : fivePolynomial w q = slackPolynomial terms w q := by
    norm_num [fivePolynomial, slackPolynomial, terms, Fin.sum_univ_succ]
    ring
  change (∫ x in Icc (0 : Fin 5 → ℝ) 1, fiveProfile x ^ 2) = _
  rw [fiveProfile, setIntegral_openSimplex_sq]
  simp_rw [hp]
  rw [integral_sq_slackPolynomial]
  norm_num [terms, Fin.sum_univ_succ, momentValue, momentCoeff, Nat.factorial]

/-- For every `m`, Maynard's functional `J₅^{(m)}` of `fiveProfile` is `40493 / 4191264000`. -/
theorem maynardJ_fiveProfile (m : Fin 5) :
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
      MathlibExt.Probability.Statistics.HighDimensional.sqL2norm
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
      MathlibExt.Probability.Statistics.HighDimensional.sqL2norm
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
  have hreal := ENNReal.toReal_le_of_le_ofReal hnonneg hcheb
  have hcover : univ ⊆ {x | S x ≤ 1 - T} ∪
      {x | 1 - T - N * ∫ t, t ∂ν ≤ |S x - N * ∫ t, t ∂ν|} := fun x _ => by
    refine (le_or_gt (S x) (1 - T)).imp id fun hx => ?_
    exact (by linarith : 1 - T - N * ∫ t, t ∂ν ≤ S x - N * ∫ t, t ∂ν).trans (le_abs_self _)
  have h := (measureReal_mono (μ := Measure.pi fun _ => ν) hcover).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h
  exact sub_le_iff_le_add.mpr (h.trans (add_le_add_right hreal _))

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

/-- For `0 ≤ T ≤ 1`, integrating the restriction of `f` to `[0, T]` over the unit interval gives
`∫₀ᵀ f`. -/
private theorem integral_indicator_Icc {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (f : ℝ → ℝ) :
    ∫ t, (Icc 0 T).indicator f t ∂μ₁ = ∫ t in (0 : ℝ)..T, f t := by
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc le_rfl hT1), integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hT0]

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

/-- For `g` measurable, `0 < v` and `s` measurable, the integral of `∏ g(xᵢ)²` over `s` is `vᴺ`
times the mass of `s` under the `N`-fold product of the measure with density `g² / v`. -/
private theorem weighted_mass (N : ℕ) {g : ℝ → ℝ} (hg : Measurable g) {v : ℝ} (hv : 0 < v)
    (s : Set (Fin N → ℝ)) (hs : MeasurableSet s) :
    ∫ x in s, ∏ i, g (x i) ^ 2 ∂Measure.pi (fun _ => μ₁) =
      v ^ N * (Measure.pi (fun _ : Fin N =>
        μ₁.withDensity (fun t => ENNReal.ofReal (g t ^ 2 / v)))).real s := by
  have hw0 (t : ℝ) : 0 ≤ g t ^ 2 / v := div_nonneg (sq_nonneg _) hv.le
  rw [Measure.pi_withDensity fun _ => (by fun_prop)]
  simp_rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => hw0 _]
  rw [withDensity_real_apply_eq_integral]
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
  · exact .of_mem_Icc 0 1
      (by fun_prop : Measurable (fun x : Fin N → ℝ => ∏ i, g (x i) ^ 2)).aemeasurable
      (ae_of_all _ fun x => ⟨Finset.prod_nonneg fun i _ => sq_nonneg _, Finset.prod_le_one₀
        (fun i _ => sq_nonneg _) fun i _ => pow_le_one₀ (hg1 _).1 (hg1 _).2⟩)
  · dsimp only
    unfold prodProfile
    by_cases hx : ∑ i, x i ≤ 1
    · rw [indicator_of_mem hx, Finset.prod_pow]
    · rw [indicator_of_notMem hx, zero_pow (by decide)]
      exact Finset.prod_nonneg fun i _ => sq_nonneg _

private theorem factor_integral {c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ∫ t, factor c T t ∂μ₁ = Real.log (1 + c * T) / c := by
  unfold factor
  rw [integral_indicator_Icc hT0 hT1,
    intervalIntegral.integral_comp_add_mul (fun t : ℝ => 1 / t) hc.ne' 1]
  simp only [mul_zero, add_zero, smul_eq_mul]
  rw [integral_one_div_of_pos (by norm_num) (by positivity), div_one, inv_mul_eq_div]

private theorem factor_moment_restrict {c T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (f : ℝ → ℝ) :
    ∫ t, f t * factor c T t ^ 2 ∂μ₁ =
      ∫ t in (0 : ℝ)..T, f t * (1 / (1 + c * t)) ^ 2 := by
  rw [← integral_indicator_Icc hT0 hT1]
  congr 1 with t
  by_cases ht : t ∈ Icc 0 T <;> simp [factor, ht]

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

private theorem integrable_factor {c T : ℝ} (hc : 0 < c) : Integrable (factor c T) μ₁ :=
  .of_mem_Icc 0 1 (measurable_factor c T).aemeasurable (ae_of_all _ (factor_bounds hc))

private theorem integrable_factor_sq {c T : ℝ} (hc : 0 < c) :
    Integrable (fun t => factor c T t ^ 2) μ₁ :=
  .of_mem_Icc 0 1 ((measurable_factor c T).pow_const 2).aemeasurable (ae_of_all _ fun t =>
    ⟨sq_nonneg _, pow_le_one₀ (factor_bounds hc t).1 (factor_bounds hc t).2⟩)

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
    rw [integral_indicator_Icc hT0 hT1, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one_div]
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
  have hI : maynardI (n + 1) F ≤ v ^ (n + 1) := by
    simpa [hv_eq] using maynardI_prodProfile_le (n + 1) hg hg1
  have hsum : (n + 1) * (u ^ 2 * (v ^ n * p)) ≤ ∑ m, maynardJ (n + 1) m F := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun m _ => hJ m)
  refine lt_maynardM_of_mul_lt_sum hFm hF1 (fun x hx => prodProfile_support _ hsup hx) hJpos ?_
  have hmul := mul_le_mul_of_nonneg_left hI hr
  rw [pow_succ] at hmul
  nlinarith [mul_lt_mul_of_pos_right hbound (pow_pos hv n)]

private noncomputable abbrev factorMeasure (c T v : ℝ) : Measure ℝ :=
  μ₁.withDensity (fun t => ENNReal.ofReal (factor c T t ^ 2 / v))

private theorem factorMeasure_probability {c T v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hv_eq : ∫ t, factor c T t ^ 2 ∂μ₁ = v) : IsProbabilityMeasure (factorMeasure c T v) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_factor_sq hc).div_const v)
      (ae_of_all _ fun t => div_nonneg (sq_nonneg _) hv.le),
    integral_div, hv_eq, div_self hv.ne', ENNReal.ofReal_one]

private theorem measurable_factorDensity (c T v : ℝ) :
    Measurable fun t => ENNReal.ofReal (factor c T t ^ 2 / v) :=
  (((measurable_factor c T).pow_const 2).div_const v).ennreal_ofReal

private theorem factorMeasure_memLp {c T v : ℝ}
    [IsProbabilityMeasure (factorMeasure c T v)] :
    MemLp (id : ℝ → ℝ) 2 (factorMeasure c T v) := by
  refine memLp_of_bounded (a := 0) (b := T) ?_ (by fun_prop) 2
  rw [ae_withDensity_iff (measurable_factorDensity c T v)]
  exact ae_of_all _ fun t ht => factor_support (c := c) fun h => ht (by
    simp [show factor c T t = 0 from h])

/-- For `0 < v`, the integral of `f` against `factorMeasure c T v` is `∫ f (factor c T)²` over
the unit interval, divided by `v`. -/
private theorem integral_factorMeasure (c T : ℝ) {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) :
    ∫ t, f t ∂factorMeasure c T v = (∫ t, f t * factor c T t ^ 2 ∂μ₁) / v := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_factorDensity c T v)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  congr 1 with t
  rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hv.le), smul_eq_mul, div_mul_eq_mul_div,
    mul_comm]

private theorem factorMeasure_mean {c T u v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hu_eq : ∫ t, factor c T t ∂μ₁ = u) (hv_eq : ∫ t, factor c T t ^ 2 ∂μ₁ = v) :
    ∫ t, t ∂factorMeasure c T v = (u - v) / (c * v) := by
  rw [integral_factorMeasure c T hv, factor_first_moment hc, hu_eq, hv_eq, div_div]

private theorem factorMeasure_variance_le {c T v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) [IsProbabilityMeasure (factorMeasure c T v)] :
    ProbabilityTheory.variance id (factorMeasure c T v) ≤ T / (c ^ 2 * v) := by
  refine (ProbabilityTheory.variance_le_expectation_sq (by fun_prop)).trans ?_
  rw [← div_div]
  exact (integral_factorMeasure c T hv (fun t => t ^ 2)).trans_le
    (div_le_div_of_nonneg_right (factor_second_moment_le hc hT0 hT1) hv.le)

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
  intro k b c T u v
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
  have hparam := parameters n hL ha0 ha1 hk
  extract_lets k b c T u v at hparam
  obtain ⟨hc, hT, hT1, hu, hv, hr, hgap, hvar, hbound⟩ := hparam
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
    weighted_mass n (measurable_factor c T) hv _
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
