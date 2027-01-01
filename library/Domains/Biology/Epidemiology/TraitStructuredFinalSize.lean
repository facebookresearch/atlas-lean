/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Final size equation for trait-structured epidemics

For a bounded nonnegative kernel, `generationGrowth` is taken on `L¹(Φ)`. Below one, the
zero profile is the only fixed point among measurable nonnegative profiles. Above one, compactness
and the two kernel regularity hypotheses give a unique nonzero profile, uniformly separated from
zero and one.

## References

* [M. C. J. Bootsma, K. M. D. Chan, O. Diekmann and H. Inaba,
  *The effect of host population heterogeneity on epidemic outbreaks*
  (§§2, 3 and 5)][bootsma2024heterogeneity].
* [M. C. J. Bootsma, K. M. D. Chan, O. Diekmann and H. Inaba,
  *The effect of host population heterogeneity on epidemic outbreaks*
  (arXiv v2, §5, Lemma 5.1–Theorem 5.5)][bootsma2024heterogeneityV2].
-/

namespace WantedExt.Biology.Epidemiology.TraitStructuredFinalSizeWanted

open MeasureTheory
open WantedExt.Biology.Epidemiology.NextGenerationOperatorWanted

@[expose] public section

/-- Trait-structured epidemic model data: a trait space `Ω` (a Borel subset of `ℝⁿ` with its
Borel `σ`-algebra and Euclidean metric, witnessed by an isometric embedding with Borel image),
a probability measure `Φ`, a population size `N`, an integrated infectivity kernel `k₀`, and a
next-generation operator `K₀` on `L¹(Φ)`. The source works on the space `𝒴` of bounded
measurable functions with the supremum norm and takes `R₀` as the spectral radius there
(Section 3). -/
structure TraitModel (Ω : Type*) [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] where
  /-- Ambient trait dimension: traits embed isometrically into `ℝⁿ`. -/
  n : ℕ
  /-- Isometric embedding of traits into `ℝⁿ` (Euclidean distance). -/
  embed : Ω → EuclideanSpace ℝ (Fin n)
  /-- Trait distribution (a probability measure). -/
  Φ : Measure Ω
  /-- Population size. -/
  N : ℝ
  /-- Integrated infectivity `k₀(x, ξ) = ∫ A(τ, x, ξ)dτ`. -/
  k0 : Ω → Ω → ℝ
  /-- Next-generation operator `(K₀ψ)(x) = N∫ k₀(x, ξ)ψ(ξ)Φ(dξ)`. -/
  K0 : Lp ℝ 1 Φ →L[ℝ] Lp ℝ 1 Φ

namespace TraitModel

/-- Standing hypotheses: the embedding is an isometry with Borel image, `Φ` is a probability
measure, `N > 0`, `k₀` is nonnegative, bounded and jointly measurable, and `K₀` acts by the
kernel. The joint measurability and boundedness of `k₀` are the source's standing regularity
(Section 2), and are needed for the integrals below. -/
structure Admissible {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (M : TraitModel Ω) : Prop where
  /-- The trait metric is the Euclidean distance via `embed`. -/
  hembed : Isometry M.embed
  /-- The trait image is a Borel subset of `ℝⁿ` (the page's trait domain). -/
  hembed_range : MeasurableSet (Set.range M.embed)
  /-- `Φ` is a probability measure (hence `Ω` is nonempty). -/
  hΦ : IsProbabilityMeasure M.Φ
  /-- Positive population size. -/
  hN : 0 < M.N
  /-- Nonnegative infectivity. -/
  hk0_nonneg : ∀ x ξ, 0 ≤ M.k0 x ξ
  /-- Bounded integrated infectivity (source Section 3). -/
  hk0_bdd : ∃ C, ∀ x ξ, |M.k0 x ξ| ≤ C
  /-- Joint measurability of the kernel (the source's standing regularity). -/
  hk0_meas : Measurable (Function.uncurry M.k0)
  /-- `K₀` acts by `(K₀ψ)(x) = N∫ k₀(x, ξ)ψ(ξ)Φ(dξ)` almost everywhere. -/
  hK0 : ∀ ψ : Lp ℝ 1 M.Φ, ((M.K0 ψ : Lp ℝ 1 M.Φ) : Ω → ℝ) =ᵐ[M.Φ]
    fun x => M.N * ∫ ξ, M.k0 x ξ * ψ ξ ∂M.Φ

/-- **Final size operator.** `F(y)(x) = 1 - e^{-(K₀y)(x)}` with
`(K₀y)(x) = N∫ k₀(x, ξ)y(ξ)Φ(dξ)`, the right-hand side of the final size equation. -/
noncomputable def finalSizeOp {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (M : TraitModel Ω) (y : Ω → ℝ) (x : Ω) : ℝ :=
  1 - Real.exp (-(M.N * ∫ ξ, M.k0 x ξ * y ξ ∂M.Φ))

/-- **Final size solutions.** A measurable nonnegative attack-rate profile `y` with `y = F(y)`
pointwise, where `y = 1 - s(∞)` for the susceptible fraction `s` of the renewal equation. -/
def IsFinalSizeSolution {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (M : TraitModel Ω) (y : Ω → ℝ) : Prop :=
  Measurable y ∧ (∀ x, 0 ≤ y x) ∧ (∀ x, y x = M.finalSizeOp y x)

/-- **Hypothesis (H1).** `L¹(Φ)`-equicontinuity of the kernel in its first argument:
`x ↦ k₀(x, ·)` is uniformly continuous into `L¹(Φ)` for the trait metric. -/
def HasEquicontinuousKernel {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (M : TraitModel Ω) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x1 x2 : Ω, dist x1 x2 < δ →
    ∫ ξ, |M.k0 x1 ξ - M.k0 x2 ξ| ∂M.Φ < ε

/-- **Iterated kernels.** `iterKernel 0 = k₀` and
`iterKernel (n+1) x ξ = ∫ k₀(x, η) (iterKernel n η ξ) Φ(dη)`. This is `0`-indexed:
`iterKernel n` is the source's `k^{n+1}`. -/
noncomputable def iterKernel {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (M : TraitModel Ω) (n : ℕ) : Ω → Ω → ℝ :=
  Nat.rec (motive := fun _ => Ω → Ω → ℝ) M.k0
    (fun _ k_prev x ξ => ∫ η, M.k0 x η * k_prev η ξ ∂M.Φ) n

/-- **Hypothesis (H2).** Some iterated kernel is uniformly positive: `inf_{x,ξ} kⁿ > 0` for all
`n ≥ m`. -/
def HasUniformlyPositiveIterate {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (M : TraitModel Ω) : Prop :=
  ∃ m, ∀ n, m ≤ n → ∃ c, 0 < c ∧ ∀ x ξ, c ≤ M.iterKernel n x ξ

end TraitModel

end

open TraitModel

open Filter Topology
open Domains.Biology.Epidemiology.NextGenerationOperator

variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {M : TraitModel Ω} (hM : M.Admissible)

-- The pointwise kernel action, before taking an almost-everywhere class.
private noncomputable def action (M : TraitModel Ω) (f : Ω → ℝ) (x : Ω) : ℝ :=
  M.N * ∫ ξ, M.k0 x ξ * f ξ ∂M.Φ

include hM in
private lemma row_meas (x : Ω) : Measurable (M.k0 x) :=
  hM.hk0_meas.comp (measurable_const.prodMk measurable_id)

include hM in
private lemma kernel_bound : ∃ B : ℝ, 0 < B ∧ ∀ x ξ, M.k0 x ξ ≤ B := by
  obtain ⟨C, hC⟩ := hM.hk0_bdd
  exact ⟨|C| + 1, by positivity, fun x ξ => by
    linarith [le_abs_self (M.k0 x ξ), hC x ξ, le_abs_self C]⟩

private lemma bounded_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC x)

include hM in
private lemma row_integrable {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (x : Ω) : Integrable (fun ξ => M.k0 x ξ * f ξ) M.Φ := by
  let prob := hM.hΦ
  obtain ⟨B, hB, hk⟩ := kernel_bound hM
  apply bounded_integrable ((row_meas hM x).mul hf) (C := B * C)
  intro ξ
  change |M.k0 x ξ * f ξ| ≤ B * C
  rw [abs_mul, abs_of_nonneg (hM.hk0_nonneg x ξ)]
  exact mul_le_mul (hk x ξ) (hb ξ) (abs_nonneg _) hB.le

include hM in
private lemma action_mono {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |g x| ≤ D) (h : f ≤ g) :
    action M f ≤ action M g := fun x =>
  mul_le_mul_of_nonneg_left (integral_mono (row_integrable hM hf hC x)
    (row_integrable hM hg hD x) (fun ξ => mul_le_mul_of_nonneg_left (h ξ) (hM.hk0_nonneg x ξ)))
    hM.hN.le

include hM in
private lemma op_mono {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |g x| ≤ D) (h : f ≤ g)
    (x : Ω) : M.finalSizeOp f x ≤ M.finalSizeOp g x :=
  sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (action_mono hM hf hg hC hD h x))) 1

private lemma op_lt_one (f : Ω → ℝ) (x : Ω) : M.finalSizeOp f x < 1 :=
  sub_lt_self _ (Real.exp_pos _)

private lemma solution_bound {y : Ω → ℝ} (hy : M.IsFinalSizeSolution y) (x : Ω) : |y x| ≤ 1 := by
  rw [abs_of_nonneg (hy.2.1 x), hy.2.2 x]
  exact (op_lt_one y x).le

include hM in
private lemma action_nonneg {f : Ω → ℝ} (hf : 0 ≤ f) (x : Ω) : 0 ≤ action M f x :=
  mul_nonneg hM.hN.le (integral_nonneg fun ξ => mul_nonneg (hM.hk0_nonneg x ξ) (hf ξ))

private lemma action_scale (f : Ω → ℝ) (a : ℝ) (x : Ω) :
    action M (fun ξ => a * f ξ) x = a * action M f x := by
  simp only [action, mul_left_comm (M.k0 x _) a, integral_const_mul]
  ring

include hM in
private lemma positive_action : IsPositive M.K0 := by
  intro φ hφ
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [hM.hK0 φ] with x hx
  rw [hx]
  apply mul_nonneg hM.hN.le (integral_nonneg_of_ae ?_)
  filter_upwards [(Lp.coeFn_nonneg φ).mpr hφ] with ξ hξ
  exact mul_nonneg (hM.hk0_nonneg x ξ) hξ

include hM in
private lemma coe_action {f : Ω → ℝ} {φ : Lp ℝ 1 M.Φ} (hf : (φ : Ω → ℝ) =ᵐ[M.Φ] f) :
    (M.K0 φ : Ω → ℝ) =ᵐ[M.Φ] action M f := by
  filter_upwards [hM.hK0 φ] with x hx
  rw [hx, action]
  congr 1
  exact integral_congr_ae (hf.mono fun ξ hξ => congrArg (M.k0 x ξ * ·) hξ)

private lemma solution_of_ae_zero {y : Ω → ℝ} (hy : M.IsFinalSizeSolution y)
    (hz : y =ᵐ[M.Φ] 0) : y = 0 := by
  funext x
  rw [hy.2.2 x, finalSizeOp, integral_eq_zero_of_ae]
  · simp
  · filter_upwards [hz] with ξ hξ
    simp [hξ]

include hM in
private lemma subcritical (hr : generationGrowth M.K0 < 1) {y : Ω → ℝ}
    (hy : M.IsFinalSizeSolution y) : y = 0 := by
  let prob := hM.hΦ
  have hm := memLp_one_iff_integrable.mpr (bounded_integrable (μ := M.Φ) hy.1 (solution_bound hy))
  let φ := hm.toLp y
  have he : (φ : Ω → ℝ) =ᵐ[M.Φ] y := hm.coeFn_toLp
  have hφ : 0 ≤ φ := (Lp.coeFn_nonneg _).mp (he.mono fun x hx => hx ▸ hy.2.1 x)
  have hle : φ ≤ M.K0 φ := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [he, coe_action hM he] with x hx hk
    rw [hx, hk, hy.2.2 x]
    change 1 - Real.exp (-action M y x) ≤ action M y x
    linarith [Real.one_sub_le_exp_neg (action M y x)]
  have hpow (n : ℕ) : φ ≤ (M.K0 ^ n) φ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hle.trans ((monotone_iff_map_nonneg M.K0).mpr (positive_action hM) ih)
  have hnorm : ‖φ‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_norm_pow_apply_zero _ hr φ) fun n => norm_le_norm_of_abs_le_abs (by
      rw [abs_of_nonneg hφ, abs_of_nonneg (hφ.trans (hpow n))]; exact hpow n)
  have hz : φ = 0 := norm_le_zero_iff.mp hnorm
  exact solution_of_ae_zero hy (he.symm.trans (hz ▸ Lp.coeFn_zero ℝ 1 M.Φ))

include hM in
private lemma iter_meas (n : ℕ) : Measurable (Function.uncurry (M.iterKernel n)) := by
  let prob := hM.hΦ
  induction n with
  | zero => exact hM.hk0_meas
  | succ n ih =>
    let g (p : (Ω × Ω) × Ω) := M.k0 p.1.1 p.2 * M.iterKernel n p.2 p.1.2
    have hg : Measurable g := (hM.hk0_meas.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (ih.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact hg.stronglyMeasurable.integral_prod_right'.measurable

include hM in
private lemma ae_zero_row_of_zero {y : Ω → ℝ} (hy : M.IsFinalSizeSolution y) {x : Ω}
    (hx : y x = 0) : ∀ᵐ ξ ∂M.Φ, M.k0 x ξ * y ξ = 0 := by
  have he := hy.2.2 x
  rw [hx, finalSizeOp] at he
  have hz : -(M.N * ∫ ξ, M.k0 x ξ * y ξ ∂M.Φ) = 0 := by
    apply Real.exp_injective
    rw [Real.exp_zero]
    linarith only [he]
  have hi : ∫ ξ, M.k0 x ξ * y ξ ∂M.Φ = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_left hM.hN.ne'
  exact (integral_eq_zero_iff_of_nonneg (fun ξ => mul_nonneg (hM.hk0_nonneg x ξ) (hy.2.1 ξ))
    (row_integrable hM hy.1 (solution_bound hy) x)).mp hi

-- A zero of a fixed point annihilates its support under every iterated row.
include hM in
private lemma iter_zero_row {y : Ω → ℝ} (hy : M.IsFinalSizeSolution y) (n : ℕ) :
    ∀ x, y x = 0 → ∀ᵐ ξ ∂M.Φ, M.iterKernel n x ξ * y ξ = 0 := by
  let prob := hM.hΦ
  induction n with
  | zero => exact fun _ hx => ae_zero_row_of_zero hM hy hx
  | succ n ih =>
    intro x hx
    let g (η ξ : Ω) := M.k0 x η * (M.iterKernel n η ξ * y ξ)
    have hg : Measurable (Function.uncurry g) := ((row_meas hM x).comp measurable_fst).mul
      ((iter_meas hM n).mul (hy.1.comp measurable_snd))
    have hz : ∀ᵐ η ∂M.Φ, ∀ᵐ ξ ∂M.Φ, g η ξ = 0 := by
      filter_upwards [ae_zero_row_of_zero hM hy hx] with η hη
      rcases mul_eq_zero.mp hη with hk | hzero
      · exact ae_of_all _ fun ξ => by simp [g, hk]
      · filter_upwards [ih η hzero] with ξ hξ
        simp [g, hξ]
    have hswap := (Measure.ae_ae_comm (p := fun η ξ => g η ξ = 0)
      (measurableSet_eq_fun hg measurable_const)).mp hz
    filter_upwards [hswap] with ξ hξ
    change (∫ η, M.k0 x η * M.iterKernel n η ξ ∂M.Φ) * y ξ = 0
    rw [← integral_mul_const]
    exact integral_eq_zero_of_ae (hξ.mono fun η hη => by simpa [g, mul_assoc] using hη)

include hM in
private lemma strictly_positive (hp : M.HasUniformlyPositiveIterate) {y : Ω → ℝ}
    (hy : M.IsFinalSizeSolution y) (hne : y ≠ 0) (x : Ω) : 0 < y x := by
  apply lt_of_le_of_ne (hy.2.1 x)
  intro hz
  obtain ⟨m, hm⟩ := hp
  obtain ⟨c, hc, hk⟩ := hm m le_rfl
  apply hne (solution_of_ae_zero hy ?_)
  filter_upwards [iter_zero_row hM hy m x hz.symm] with ξ hξ
  exact (mul_eq_zero.mp hξ).resolve_left (hc.trans_le (hk x ξ)).ne'

include hM in
private lemma op_continuous (hc : M.HasEquicontinuousKernel) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) : Continuous (M.finalSizeOp f) := by
  let prob := hM.hΦ
  have hi (x : Ω) : Integrable (M.k0 x) M.Φ := by
    obtain ⟨C, hC⟩ := hM.hk0_bdd
    exact bounded_integrable (row_meas hM x) (hC x)
  have hcont : Continuous (fun x => ∫ ξ, M.k0 x ξ * f ξ ∂M.Φ) := by
    apply Metric.continuous_iff.mpr
    intro b ε hε
    obtain ⟨δ, hd, h⟩ := hc ε hε
    refine ⟨δ, hd, fun a hab => lt_of_le_of_lt ?_ (h a b hab)⟩
    rw [Real.dist_eq, ← integral_sub (row_integrable hM hf hb a) (row_integrable hM hf hb b)]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ((hi a).sub (hi b)).abs
    apply ae_of_all
    intro ξ
    change |M.k0 a ξ * f ξ - M.k0 b ξ * f ξ| ≤ |M.k0 a ξ - M.k0 b ξ|
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb ξ)
  exact continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul hcont).neg)

include hM in
private lemma solution_continuous (hc : M.HasEquicontinuousKernel) {y : Ω → ℝ}
    (hy : M.IsFinalSizeSolution y) : Continuous y :=
  (op_continuous hM hc hy.1 (solution_bound hy)).congr (fun x => (hy.2.2 x).symm)

omit [MeasurableSpace Ω] [BorelSpace Ω] in
private lemma uniform_lower [CompactSpace Ω] {f : Ω → ℝ} (hc : Continuous f)
    (hp : ∀ x, 0 < f x) : ∃ a, 0 < a ∧ ∀ x, a ≤ f x := by
  obtain ⟨a, ha, h⟩ := isCompact_univ.exists_forall_le' hc.continuousOn (fun x _ => hp x)
  exact ⟨a, ha, fun x => h x (Set.mem_univ _)⟩

-- Strict concavity of the nonlinear response prevents two positive profiles from touching
-- at a maximal ratio greater than one.
private lemma response_scale_lt {k t : ℝ} (hk : 1 < k) (ht : 0 < t) :
    1 - Real.exp (-(k * t)) < k * (1 - Real.exp (-t)) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (-(k * t))) (Set.mem_univ 0)
    (neg_ne_zero.mpr (mul_pos hk0 ht).ne')
    (show 0 < 1 / k by positivity) (sub_pos.mpr ((div_lt_one hk0).mpr hk)) (by ring)
  rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero, show 1 / k * -(k * t) = -t by field_simp,
    smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hconv
  field_simp [hk0.ne'] at hconv
  rw [mul_comm t k] at hconv
  linarith only [hconv]

include hM in
private lemma compare_solutions [CompactSpace Ω] (hc : M.HasEquicontinuousKernel)
    {y z : Ω → ℝ} (hy : M.IsFinalSizeSolution y) (hz : M.IsFinalSizeSolution z)
    (hpos : ∀ x, 0 < z x) : y ≤ z := by
  let prob := hM.hΦ
  have inhabitedΩ := nonempty_of_isProbabilityMeasure M.Φ
  have hratio := (solution_continuous hM hc hy).div (solution_continuous hM hc hz)
    (fun x => (hpos x).ne')
  obtain ⟨a, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hratio.continuousOn
  let k := y a / z a
  have hle (x : Ω) : y x ≤ k * z x := (div_le_iff₀ (hpos x)).mp (hmax (Set.mem_univ x))
  suffices hk : k ≤ 1 from fun x => (hle x).trans (mul_le_of_le_one_left (hz.2.1 x) hk)
  by_contra! hk
  have hk0 : 0 < k := zero_lt_one.trans hk
  let t := action M z a
  have ht : 0 < t := by
    by_contra! h
    have he : t = 0 := le_antisymm h (action_nonneg hM hz.2.1 a)
    have hza : z a = 1 - Real.exp (-t) := hz.2.2 a
    simp only [he, neg_zero, Real.exp_zero, sub_self] at hza
    exact (hpos a).ne' hza
  have hT := action_mono hM hy.1 (measurable_const.mul hz.1) (solution_bound hy)
    (C := 1) (D := k) (fun x => by
      change |k * z x| ≤ k
      rw [abs_mul, abs_of_pos hk0]
      exact mul_le_of_le_one_right hk0.le (solution_bound hz x)) hle a
  change action M y a ≤ action M (fun x => k * z x) a at hT
  rw [action_scale] at hT
  have hya : y a ≤ 1 - Real.exp (-(k * t)) := by
    rw [hy.2.2 a]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hT)) 1
  have hza : z a = 1 - Real.exp (-t) := hz.2.2 a
  have he : y a = k * z a := (div_mul_cancel₀ _ (hpos a).ne').symm
  linarith only [hya.trans_lt (response_scale_lt hk ht), he.trans (congrArg (k * ·) hza)]

include hM in
private lemma action_upper {B : ℝ} (hk : ∀ x ξ, M.k0 x ξ ≤ B) {f : Ω → ℝ}
    (hf : Integrable f M.Φ) (hp : 0 ≤ᵐ[M.Φ] f) (x : Ω) :
    action M f x ≤ M.N * B * ∫ ξ, f ξ ∂M.Φ := by
  rw [action, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hM.hN.le
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hf.const_mul B) ?_
  · exact hp.mono fun ξ hξ => mul_nonneg (hM.hk0_nonneg x ξ) hξ
  · exact hp.mono fun ξ hξ => mul_le_mul_of_nonneg_right (hk x ξ) hξ

-- A strictly positive supersolution bounds every scaled orbit after its first step.
include hM in
private lemma growth_le_of_supersolution {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    {w : Ω → ℝ} (hw : Integrable w M.Φ) (hl : ∀ x, d ≤ w x)
    (hs : ∀ x, action M w x ≤ r * w x) : generationGrowth M.K0 ≤ r := by
  by_contra! hlarge
  let L := r⁻¹ • M.K0
  have hr' : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have scale_mono {a : ℝ} (ha : 0 ≤ a) {f g : Lp ℝ 1 M.Φ} (hle : f ≤ g) : a • f ≤ a • g := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_smul a f, Lp.coeFn_smul a g, (Lp.coeFn_le _ _).mpr hle]
      with x hfx hgx hx
    rw [hfx, hgx]
    exact mul_le_mul_of_nonneg_left hx ha
  have hp : IsPositive L := fun f hf => by
    change 0 ≤ r⁻¹ • M.K0 f
    simpa using scale_mono hr' (positive_action hM f hf)
  have hmono := (monotone_iff_map_nonneg L).mpr hp
  have hL : 1 < generationGrowth L := by
    change 1 < gelfandRadius (r⁻¹ • M.K0)
    rw [gelfandRadius_smul, Real.norm_of_nonneg hr', inv_mul_eq_div]
    exact (one_lt_div hr).mpr hlarge
  obtain ⟨φ, hφ, hunb⟩ := exists_nonneg_unbounded_of_one_lt L hp hL
  let v := (memLp_one_iff_integrable.mpr hw).toLp w
  have hv : (v : Ω → ℝ) =ᵐ[M.Φ] w := MemLp.coeFn_toLp _
  have hsup : L v ≤ v := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_smul r⁻¹ (M.K0 v), coe_action hM hv, hv] with x hx hk hwx
    change (r⁻¹ • M.K0 v) x ≤ v x
    rw [hx, Pi.smul_apply, smul_eq_mul, hk, hwx, inv_mul_eq_div]
    exact (div_le_iff₀ hr).mpr ((hs x).trans_eq (mul_comm _ _))
  obtain ⟨B, _, hk⟩ := kernel_bound hM
  let A := r⁻¹ * (M.N * B * ∫ ξ, φ ξ ∂M.Φ)
  let b := max 0 (A / d)
  have hb : 0 ≤ b := le_max_left ..
  have hfirst : L φ ≤ b • v := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_smul r⁻¹ (M.K0 φ), hM.hK0 φ, Lp.coeFn_smul b v, hv]
      with x hx ha hbv hvx
    change (r⁻¹ • M.K0 φ) x ≤ (b • v) x
    rw [hx, hbv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ha, hvx]
    calc r⁻¹ * action M φ x ≤ A := mul_le_mul_of_nonneg_left
           (action_upper hM hk (memLp_one_iff_integrable.mp (Lp.memLp φ))
             ((Lp.coeFn_nonneg _).mpr hφ) x) hr'
      _ ≤ b * d := (div_le_iff₀ hd).mp (le_max_right ..)
      _ ≤ b * w x := mul_le_mul_of_nonneg_left (hl x) hb
  have horb (n : ℕ) : 0 ≤ (L ^ (n + 1)) φ ∧ (L ^ (n + 1)) φ ≤ b • v := by
    induction n with
    | zero => simpa using And.intro (hp φ hφ) hfirst
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      refine ⟨hp _ ih.1, (hmono ih.2).trans ?_⟩
      rw [map_smul]
      exact scale_mono hb hsup
  apply hunb
  refine ⟨max ‖φ‖ ‖b • v‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨h0, hle⟩ := horb n
    apply le_trans _ (le_max_right ..)
    apply norm_le_norm_of_abs_le_abs
    simpa only [abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)] using hle

include hM in
private lemma op_pos (hp : M.HasUniformlyPositiveIterate) {f : Ω → ℝ} (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) (hf0 : ∀ x, 0 < f x) (x : Ω) : 0 < M.finalSizeOp f x := by
  apply sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hM.hN ?_)))
  have hnn : 0 ≤ fun ξ => M.k0 x ξ * f ξ := fun ξ => mul_nonneg (hM.hk0_nonneg x ξ) (hf0 ξ).le
  apply lt_of_le_of_ne (integral_nonneg hnn)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg hnn (row_integrable hM hf hf1 x)).mp he.symm
  obtain ⟨m, hm⟩ := hp
  obtain ⟨c, hc, hk⟩ := hm (m + 1) (Nat.le_succ _)
  apply (hc.trans_le (hk x x)).ne'
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with ξ hξ
  rw [(mul_eq_zero.mp hξ).resolve_right (hf0 ξ).ne', zero_mul]
  rfl

-- Descend from the constant upper solution. Each finite iterate is positive and continuous.
private noncomputable def upperIter (M : TraitModel Ω) : ℕ → Ω → ℝ
  | 0 => fun _ => 1
  | n + 1 => M.finalSizeOp (upperIter M n)

include hM in
private lemma upperIter_bounds (hc : M.HasEquicontinuousKernel) (hp : M.HasUniformlyPositiveIterate)
    (n : ℕ) : Continuous (upperIter M n) ∧ ∀ x, 0 < upperIter M n x ∧ upperIter M n x ≤ 1 := by
  induction n with
  | zero => exact ⟨continuous_const, fun _ => ⟨zero_lt_one, le_rfl⟩⟩
  | succ n ih =>
    have hb (x : Ω) : |upperIter M n x| ≤ 1 := by rw [abs_of_pos (ih.2 x).1]; exact (ih.2 x).2
    exact ⟨op_continuous hM hc ih.1.measurable hb, fun x =>
      ⟨op_pos hM hp ih.1.measurable hb (fun ξ => (ih.2 ξ).1) x, (op_lt_one _ x).le⟩⟩

include hM in
private lemma supercritical [CompactSpace Ω] (hc : M.HasEquicontinuousKernel)
    (hp : M.HasUniformlyPositiveIterate) (hr : 1 < generationGrowth M.K0) :
    ∃ y, M.IsFinalSizeSolution y ∧ y ≠ 0 := by
  let prob := hM.hΦ
  let u := upperIter M
  have hu := upperIter_bounds hM hc hp
  have hm (n : ℕ) : Measurable (u n) := (hu n).1.measurable
  have hb (n : ℕ) (x : Ω) : |u n x| ≤ 1 := by rw [abs_of_pos ((hu n).2 x).1]; exact ((hu n).2 x).2
  have hstep (n : ℕ) : u (n + 1) ≤ u n := by
    induction n with
    | zero => exact fun x => ((hu 1).2 x).2
    | succ n ih => exact fun x => op_mono hM (hm _) (hm _) (hb _) (hb _) ih x
  let y (x : Ω) := ⨅ n, u n x
  have lower (x : Ω) : 0 ∈ lowerBounds (Set.range fun n => u n x) := by
    rintro _ ⟨n, rfl⟩
    exact ((hu n).2 x).1.le
  have hlim (x : Ω) : Tendsto (fun n => u n x) atTop (𝓝 (y x)) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => hstep n x) ⟨0, lower x⟩
  obtain ⟨B, _, hk⟩ := kernel_bound hM
  have hTlim (x : Ω) : Tendsto (fun n => action M (u n) x) atTop (𝓝 (action M y x)) := by
    apply Tendsto.const_mul
    apply tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => ((row_meas hM x).mul (hm n)).aestronglyMeasurable) (integrable_const B)
    · intro n
      apply ae_of_all
      intro ξ
      change ‖M.k0 x ξ * u n ξ‖ ≤ B
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM.hk0_nonneg x ξ)]
      exact (mul_le_of_le_one_right (hM.hk0_nonneg x ξ) (hb n ξ)).trans (hk x ξ)
    · exact ae_of_all _ fun ξ => (hlim ξ).const_mul _
  have hy : M.IsFinalSizeSolution y := by
    refine ⟨.iInf hm, fun x => le_ciInf (fun n => ((hu n).2 x).1.le), fun x => ?_⟩
    apply tendsto_nhds_unique ((hlim x).comp (tendsto_add_atTop_nat 1))
    exact tendsto_const_nhds.sub ((Real.continuous_exp.tendsto _).comp (hTlim x).neg)
  refine ⟨y, hy, fun hz => ?_⟩
  -- At a zero limit the total mass tends to zero, so the linear action becomes uniformly small.
  have hmass : Tendsto (fun n => ∫ ξ, u n ξ ∂M.Φ) atTop (𝓝 0) := by
    rw [← integral_zero' (μ := M.Φ) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    · exact fun n => ae_of_all _ fun ξ => by simpa only [Real.norm_eq_abs] using hb n ξ
    · exact ae_of_all _ fun ξ => by simpa [hz] using hlim ξ
  obtain ⟨r, hr1, hrR⟩ := exists_between hr
  have hsmall := (hmass.const_mul (M.N * B)).eventually_lt_const
    (show M.N * B * 0 < r - 1 by linarith)
  obtain ⟨n, hn⟩ := hsmall.exists
  obtain ⟨d, hd, hlow⟩ := uniform_lower (hu n).1 fun x => ((hu n).2 x).1
  apply hrR.not_ge (growth_le_of_supersolution hM (zero_lt_one.trans hr1) hd
    (bounded_integrable (hm n) (hb n)) hlow ?_)
  intro x
  let t := action M (u n) x
  have ht₁ : t ≤ r - 1 := (action_upper hM hk (bounded_integrable (hm n) (hb n))
    (ae_of_all _ fun ξ => ((hu n).2 ξ).1.le) x).trans hn.le
  have hlin : t ≤ (1 + t) * (1 - Real.exp (-t)) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith only [h]
  have he : u (n + 1) x = 1 - Real.exp (-t) := rfl
  rw [← he] at hlin
  exact hlin.trans (mul_le_mul (by linarith only [ht₁]) (hstep n x) ((hu _).2 x).1.le
    (zero_lt_one.trans hr1).le)

/-- **Final size equation for trait-structured epidemics** (Bootsma, Chan, Diekmann and Inaba).
With `R₀ = generationGrowth K₀` the Gelfand radius of the next-generation operator on `L¹(Φ)`:

1. `F` is order preserving on bounded measurable real profiles (the bounds ensure the kernel
   integrals are integrable).
2. Every nonnegative solution satisfies `y < 1` pointwise.
3. (Theorem 5.2) If `R₀ < 1`, only the trivial solution `y = 0` exists.
4. (Lemma 5.3) Under (H2), every nontrivial solution is strictly positive on `Ω`.
5. (Theorem 5.4) If `Ω` is compact and (H1), (H2) hold, there is at most one nontrivial solution.
6. (Theorem 5.5) If `Ω` is compact, (H1), (H2) hold and `R₀ > 1`, there is exactly one
   nontrivial solution, bounded away from `0` and `1`.

The background renewal equation for `s(t, x)` and the infectivity `A(τ, x, ξ)` are not
formalized: the statement takes the integrated kernel `k₀` as primitive. Joint measurability
and boundedness of `k₀`, and boundedness of the profiles in item 1, are the source's standing
regularity (Section 2), ensuring the kernel integrals are well defined. `IsProbabilityMeasure`
forces `Ω` nonempty.

Source: M. Bootsma, D. Chan, O. Diekmann and H. Inaba, "The effect of host population
heterogeneity on epidemic outbreaks", Mathematics in Applied Sciences and Engineering 5 (2024),
1–35, https://doi.org/10.5206/mase/16718; arXiv:2308.06593v2, Lemma 5.1 (items 1–2),
Theorem 5.2 (item 3), Lemma 5.3 (item 4), Theorems 5.4 and 5.5 (items 5–6). -/
public theorem trait_structured_final_size {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (M : TraitModel Ω) (hM : M.Admissible) :
    (∀ y1 y2 : Ω → ℝ, Measurable y1 → Measurable y2 →
      (∃ C1, ∀ x, |y1 x| ≤ C1) → (∃ C2, ∀ x, |y2 x| ≤ C2) →
      (∀ x, y1 x ≤ y2 x) → ∀ x, M.finalSizeOp y1 x ≤ M.finalSizeOp y2 x) ∧
    (∀ y, M.IsFinalSizeSolution y → ∀ x, y x < 1) ∧
    (generationGrowth M.K0 < 1 → ∀ y, M.IsFinalSizeSolution y → y = 0) ∧
    (M.HasUniformlyPositiveIterate →
      ∀ y, M.IsFinalSizeSolution y → y ≠ 0 → ∀ x, 0 < y x) ∧
    (CompactSpace Ω → M.HasEquicontinuousKernel → M.HasUniformlyPositiveIterate →
      ∀ y1 y2, M.IsFinalSizeSolution y1 → y1 ≠ 0 →
        M.IsFinalSizeSolution y2 → y2 ≠ 0 → y1 = y2) ∧
    (CompactSpace Ω → M.HasEquicontinuousKernel → M.HasUniformlyPositiveIterate →
      1 < generationGrowth M.K0 →
      (∃! y, M.IsFinalSizeSolution y ∧ y ≠ 0) ∧
      ∀ y, M.IsFinalSizeSolution y → y ≠ 0 →
        ∃ ε, 0 < ε ∧ ∀ x, ε ≤ y x ∧ y x ≤ 1 - ε) := by
  have unique_sol [CompactSpace Ω] (hc : M.HasEquicontinuousKernel)
      (hp : M.HasUniformlyPositiveIterate) {y z : Ω → ℝ}
      (hy : M.IsFinalSizeSolution y) (hne : y ≠ 0) (hz : M.IsFinalSizeSolution z) (hnz : z ≠ 0) :
      y = z := le_antisymm (compare_solutions hM hc hy hz (strictly_positive hM hp hz hnz))
        (compare_solutions hM hc hz hy (strictly_positive hM hp hy hne))
  refine ⟨?_, ?_, fun hr _ hy => subcritical hM hr hy, fun hp _ hy => strictly_positive hM hp hy,
    fun _ hc hp _ _ => unique_sol hc hp, ?_⟩
  · rintro f g hf hg ⟨_, hC⟩ ⟨_, hD⟩ h x
    exact op_mono hM hf hg hC hD h x
  · intro y hy x
    rw [hy.2.2 x]
    exact op_lt_one _ _
  · intro _ hc hp hr
    obtain ⟨y, hy, hne⟩ := supercritical hM hc hp hr
    refine ⟨⟨y, ⟨hy, hne⟩, fun z hz => unique_sol hc hp hz.1 hz.2 hy hne⟩, ?_⟩
    intro z hz hnz
    have hcont := solution_continuous hM hc hz
    obtain ⟨a, ha, hl⟩ := uniform_lower hcont (strictly_positive hM hp hz hnz)
    obtain ⟨b, hb, hu⟩ := uniform_lower (continuous_const.sub hcont) (fun x =>
      sub_pos.mpr ((hz.2.2 x).trans_lt (op_lt_one _ _)))
    exact ⟨min a b, lt_min ha hb, fun x => ⟨(min_le_left ..).trans (hl x), by
      have := (min_le_right a b).trans (hu x)
      change min a b ≤ 1 - z x at this
      linarith⟩⟩

end WantedExt.Biology.Epidemiology.TraitStructuredFinalSizeWanted
