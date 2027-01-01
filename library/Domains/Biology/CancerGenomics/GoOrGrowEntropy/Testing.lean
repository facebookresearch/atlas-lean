/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowEntropy.WeakGradients
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Consistency for smooth space-time tests

Test the discrete balances with a nearby spatial jet at each left endpoint. The
space is finite but depends on the step: an error of order `h²` per cell suffices even in the
unscaled differences. The coefficient penalty vanishes by the cumulative energy estimate.
-/

open Filter Set MeasureTheory Topology Real Metric
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

@[expose] public section

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

variable {n k : ℕ} {M : EntropyModel n} {K h ε δ C : ℝ} {φ : Fin k → E n → ℝ}
    {P : M.Probes} {F : M.Approximation P} {m₀ p₀ v₀ : E n → ℝ} {T : ℝ}

namespace Trajectory

variable (t : M.Trajectory K h ε δ C φ)

/-- Spatially tested right hand side at step `j`. -/
noncomputable def rhs (c : Component) (j : ℕ) (ψ : E n → ℝ) :=
  (t.u j).testRhs (t.u (j + 1)) (t.q j) c ψ

/-- Error in the unpenalized step equation for an arbitrary spatial test. -/
noncomputable def error (c : Component) (j : ℕ) (ψ : E n → ℝ) :=
  (t.u (j + 1)).moment c ψ - (t.u j).moment c ψ - h * ∫ x in M.Ω, t.rhs c j ψ x

/-- Spatial integrability of the right hand side for a `C¹` test on the closure. -/
lemma rhs_integrable (c : Component) (j : ℕ) {ψ : E n → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (closure M.Ω)) : IntegrableOn (t.rhs c j ψ) M.Ω := by
  exact (((t.u j).continuous_testRhs (t.u (j + 1)) c
    (trial_smooth M t.smooth (t.a j)) hψ).integrableOn_compact
    M.domain.2.2.2.1.isCompact_closure).mono_set subset_closure

private lemma subtract (c : Component) (j : ℕ) {f g : E n → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    t.error c j f - t.error c j g = t.error c j (f - g) := by
  have he (u : M.State K) : u.moment c (f - g) = u.moment c f - u.moment c g := by
    unfold State.moment
    simp only [Pi.sub_apply, mul_sub]
    exact integral_sub (u.integrable_moment c hf.contDiffOn)
      (u.integrable_moment c hg.contDiffOn)
  have hr : (∫ x in M.Ω, t.rhs c j (f - g) x) =
      (∫ x in M.Ω, t.rhs c j f x) - ∫ x in M.Ω, t.rhs c j g x := by
    rw [← integral_sub (t.rhs_integrable c j hf.contDiffOn) (t.rhs_integrable c j hg.contDiffOn)]
    apply setIntegral_congr_fun M.open_domain.measurableSet
    intro x hx
    have hd (i : Fin n) : M.dx (f - g) i x = M.dx f i x - M.dx g i x := by
      have h := M.domain.uniqueDiffOn_closure x (subset_closure hx)
      rw [dx, fderivWithin_sub h ((hf.differentiable one_ne_zero x).differentiableWithinAt)
        ((hg.differentiable one_ne_zero x).differentiableWithinAt), sub_apply]
      rfl
    by_cases hc : c = .migrating <;>
      simp [rhs, State.testRhs, hc, hd, mul_sub, Finset.sum_sub_distrib]
    ring
  unfold error
  rw [he, he, hr]
  ring

private lemma test_difference {f g : E n → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {x : E n} (hx : x ∈ closure M.Ω) {r : ℝ} (he : dist (jet f x) (jet g x) ≤ r) :
    |(f - g) x| ≤ r ∧ ∀ i, |M.dx (f - g) i x| ≤ r := by
  rw [jet, jet, Prod.dist_eq, max_le_iff, Real.dist_eq, dist_eq_norm] at he
  refine ⟨he.1, ?_⟩
  intro i
  have hs := M.domain.uniqueDiffOn_closure x hx
  have hd := ((hf.differentiable one_ne_zero x).hasFDerivAt.sub
    (hg.differentiable one_ne_zero x).hasFDerivAt).hasFDerivWithinAt.fderivWithin hs
  rw [dx, hd, ← Real.norm_eq_abs]
  exact ((fderiv ℝ f x - fderiv ℝ g x).le_opNorm (EuclideanSpace.single i 1)).trans
    (by simpa using he.2)

private lemma small_spatial (M : EntropyModel n) :
    ∃ A > 0, ∀ {k : ℕ} {K h ε δ C : ℝ} {φ : Fin k → E n → ℝ}
      (t : M.Trajectory K h ε δ C φ), h ≤ 1 → ∀ c j (f : E n → ℝ),
      ContDiffOn ℝ 1 f (closure M.Ω) → (∀ x ∈ closure M.Ω, |f x| ≤ h ^ 2 ∧
        ∀ i, |M.dx f i x| ≤ h ^ 2) → |t.error c j f| ≤ A * h ^ 2 * t.size j := by
  obtain ⟨B, hB, hb⟩ := State.integral_estimates M
  refine ⟨3 * B, by positivity, ?_⟩
  intro k K h ε δ C φ t h₁ c j f hf hsmall
  have hh := t.step.pos
  have hq : ContDiffOn ℝ 1 (t.q j) (closure M.Ω) := trial_smooth M t.smooth _
  have he (u : M.State K) := hb hf (sq_pos_of_pos hh) hsmall (t.u j) u hq c
  have hs := t.size_nonneg j
  have ho := t.sample_total_le false j
  have hu := t.sample_total_le true j
  have hn := (t.u j).mass_bounds.1.trans (t.u j).mass_bounds.2
  have hr := (he (t.u (j + 1))).2
  have h₀ := ((he (t.u j)).1).trans (mul_le_mul_of_nonneg_left ho (by positivity))
  have h₂ := ((he (t.u (j + 1))).1).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  unfold error rhs
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos hh]
  apply (add_le_add_left (abs_sub _ _) _).trans
  have ht := mul_le_of_le_one_left (abs_nonneg (∫ x in M.Ω, t.rhs c j f x)) h₁
  unfold rhs at ht
  have hx : (t.u (j + 1)).total + (t.u (j + 1)).loss (t.q j) ≤ t.size j := by
    unfold size
    linarith only [hn]
  linarith only [h₀, h₂, ht, hr.trans (mul_le_mul_of_nonneg_left hx (by positivity))]

/-- For any model, a trial field approximating a `C¹` spatial test in value and derivative to
within `h²` on the closure bounds the absolute step error by a model constant times `h²` times
the cell size, plus the coefficient penalty norm. Both functions are `C¹` and `h ≤ 1`. -/
theorem test_error (M : EntropyModel n) :
    ∃ A > 0, ∀ {k : ℕ} {K h ε δ C : ℝ} {φ : Fin k → E n → ℝ}
      (t : M.Trajectory K h ε δ C φ), h ≤ 1 → ∀ c j (f : E n → ℝ) (i : Fin k),
      ContDiff ℝ 1 f → ContDiff ℝ 1 (φ i) →
      (∀ x ∈ closure M.Ω, dist (jet f x) (jet (φ i) x) ≤ h ^ 2) →
      |t.error c j f| ≤ A * h ^ 2 * t.size j + h * ε * ‖t.a j‖ := by
  obtain ⟨A, hA, ha⟩ := small_spatial M
  refine ⟨A, hA, ?_⟩
  intro k K h ε δ C φ t hh c j f i hf hg he
  have hp := mul_pos t.step.pos t.penalty
  have hl := ha t hh c j (f - φ i) (hf.sub hg).contDiffOn
    (fun x hx => test_difference hf hg hx (he x hx))
  rw [← t.subtract c j hf hg] at hl
  have hr : |t.error c j (φ i)| ≤ h * ε * ‖t.a j‖ := by
    unfold error rhs
    rw [t.test_balance c j i, sub_right_comm, sub_self, zero_sub, abs_neg]
    split
    · rw [abs_mul, abs_of_pos hp, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) hp.le
    · rw [abs_zero]; positivity
  linarith only [abs_sub_abs_le_abs_sub (t.error c j f) (t.error c j (φ i)), hl, hr]

end Trajectory

variable {ψ : E n → ℝ → ℝ}

/-- Smooth space-time tests have continuous classical time derivative on the full product. -/
lemma time_continuous (hψ : IsTestFunction T ψ) :
    Continuous (fun z : E n × ℝ => deriv (ψ z.1) z.2) := by
  let D := fderiv ℝ (Function.uncurry ψ)
  have hd : Continuous D := hψ.1.continuous_fderiv (by simp)
  have he (z : E n × ℝ) : deriv (ψ z.1) z.2 = D z (0, 1) := by
    have hline : HasDerivAt (fun t => (z.1, t)) ((0 : E n), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
    exact (HasFDerivAt.comp_hasDerivAt (f := fun t => (z.1, t)) z.2
      (hψ.1.differentiable (by simp) z).hasFDerivAt hline).deriv
  simp_rw [he]
  exact hd.clm_apply continuous_const

/-- A slice of a space-time test is `C¹` on all of space. -/
lemma slice_smooth (hψ : IsTestFunction T ψ) (s : ℝ) : ContDiff ℝ 1 (fun x => ψ x s) :=
  (hψ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (contDiff_prodMk_left s)

/-- Smooth space-time tests have continuous classical spatial partial derivatives. -/
lemma partial_continuous (hψ : IsTestFunction T ψ) (i : Fin n) :
    Continuous (fun z : E n × ℝ => partialDeriv i (fun x => ψ x z.2) z.1) := by
  let D := fderiv ℝ (Function.uncurry ψ)
  have hd : Continuous D := hψ.1.continuous_fderiv (by simp)
  have he (z : E n × ℝ) : partialDeriv i (fun x => ψ x z.2) z.1 =
      D z (EuclideanSpace.single i 1, 0) := by
    have h := (hψ.1.differentiable (by simp) z).hasFDerivAt.comp z.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
    exact congrArg (fun L : E n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h.fderiv
  simp_rw [he]
  exact hd.clm_apply continuous_const

namespace Approximation

variable (F : M.Approximation P)

/-- Spatially tested right hand side using the left test value and the new state. -/
noncomputable def sampled (c : Component) (ψ : E n → ℝ → ℝ) (l : ℕ) (z : E n × ℝ) : ℝ :=
  let j := ⌊z.2 / F.h l⌋₊
  (F.path l).rhs c j (fun x => ψ x (j * F.h l)) z.1

/-- Sum of the signed testing errors through the last time cell. -/
noncomputable def defect (T : ℝ) (c : Component) (ψ : E n → ℝ → ℝ) (l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (F.count T l), (F.path l).error c j (fun x => ψ x (j * F.h l))

private lemma defect_le (hr : Refines F m₀ p₀ v₀) (hT : 0 < T) (hψ : IsTestFunction T ψ)
    (c : Component) : ∃ A > 0, ∀ᶠ l in atTop, |F.defect T c ψ l| ≤
      A * F.h l * ((2 * (T + 1) + F.δ⁻¹) * F.bound T) + √((T + 1) * F.ε l * F.bound T) := by
  obtain ⟨L, _, hL⟩ := test_class_uniform M hT.le hψ.1
  obtain ⟨A, hA, ha⟩ := Trajectory.test_error M
  refine ⟨A, hA, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop L)] with l hl
  let N := F.count T l
  let t := F.path l
  have hh := t.step.pos
  have hδ := t.margin
  have hε := t.penalty
  have hcut := (F.count_bounds hT.le l).2
  have htop := F.ceiling_le hT.le l N le_rfl
  have h₀ := (t.u 0).mass_bounds
  have hceil : 0 ≤ t.ceiling N := mul_nonneg (h₀.1.trans h₀.2) (exp_pos _).le
  have hs (j) (hj : j ∈ Finset.range N) :
      |t.error c j (fun x => ψ x (j * F.h l))| ≤
        A * F.h l * (F.h l * t.size j) + F.h l * F.ε l * ‖t.a j‖ := by
    have hj' : j ≤ ⌊T / F.h l⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have ht := (le_div_iff₀ hh).mp
      ((Nat.cast_le.mpr hj').trans (Nat.floor_le (div_nonneg hT.le hh.le)))
    obtain ⟨hf, hb, hc⟩ := hL (j * F.h l) ⟨by positivity, ht⟩
    obtain ⟨i, hi⟩ := hr.nets l (fun x => ψ x (j * F.h l))
      ⟨hf, fun x hx => (hb x hx).trans hl,
        fun x hx y hy => (hc x hx y hy).trans (mul_le_mul_of_nonneg_right hl dist_nonneg)⟩
    apply (ha t (F.step_le l) c j _ i hf (hr.regular l i) hi).trans_eq
    ring
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum hs).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (mul_pos hA hh).le
    apply (t.sum_size N).trans
    exact mul_le_mul (by unfold N; linarith only [hcut]) htop hceil (by positivity)
  · apply (t.penalty_sum N).trans
    apply sqrt_le_sqrt
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcut hε.le) htop hceil
      (mul_nonneg (by positivity) hε.le)

/-- On a positive time horizon, the accumulated testing defect for a smooth test supported
away from the terminal time tends to zero for a refining family. -/
theorem vanishing_defect (hr : Refines F m₀ p₀ v₀) (hT : 0 < T) (hψ : IsTestFunction T ψ)
    (c : Component) : Tendsto (F.defect T c ψ) atTop (𝓝 0) := by
  obtain ⟨A, _, h⟩ := F.defect_le hr hT hψ c
  have he := ((F.mesh.const_mul A).mul_const ((2 * (T + 1) + F.δ⁻¹) * F.bound T)).add
    (((hr.penalties.const_mul (T + 1)).mul_const (F.bound T)).sqrt)
  simp only [mul_zero, zero_mul, sqrt_zero, add_zero] at he
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_zero_right, Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => abs_nonneg _) h

private lemma time_integral (hT : 0 < T) (hψ : IsTestFunction T ψ) (c : Component) (l : ℕ) :
    let tr := F.path l
    let N := F.count T l
    let U := (N : ℝ) * F.h l
    (∑ j ∈ Finset.range N, ((tr.u (j + 1)).moment c (fun x => ψ x (j * F.h l)) -
        (tr.u j).moment c (fun x => ψ x (j * F.h l)))) =
      -(∫ z in M.Ω ×ˢ Ioo 0 U, F.density true c l z * deriv (ψ z.1) z.2) -
        (tr.u 0).moment c (fun x => ψ x 0) := by
  intro tr N U
  have hh := tr.step.pos
  let a (i : ℕ) := (tr.u i).value c
  let f (j : ℕ) (x : E n) := ψ x (j * F.h l)
  have hi (i j) := (tr.u i).integrable_moment c (slice_smooth hψ (j * F.h l)).contDiffOn
  have ha (i) := (((tr.u i).value_smooth c).continuousOn.integrableOn_compact (μ := volume)
    M.domain.2.2.2.1.isCompact_closure).mono_set subset_closure
  have hgrid := (grid_space_integral M.open_domain hh (f := fun i => a (i + 1))
    (fun i => ha (i + 1)) N).1
  let D (z : E n × ℝ) := deriv (ψ z.1) z.2
  have hd : Continuous D := time_continuous hψ
  have hcompact := M.domain.2.2.2.1.isCompact_closure.prod (isCompact_Icc (a := 0) (b := U))
  obtain ⟨B, hb⟩ := hcompact.exists_bound_of_continuousOn hd.continuousOn
  have hint : IntegrableOn (fun z => F.density true c l z * D z) (M.Ω ×ˢ Ioo 0 U) := by
    apply hgrid.mul_bdd hd.aestronglyMeasurable (c := B)
    exact ae_restrict_of_forall_mem (M.open_domain.measurableSet.prod measurableSet_Ioo)
      fun z hz => hb z ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
  have hf (x : E n) : ContDiff ℝ 1 (ψ x) :=
    (hψ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (contDiff_prodMk_right x)
  obtain ⟨T', ht, hz⟩ := hψ.2
  have hend (x) : ψ x U = 0 := hz _ _ (ht.trans (F.count_bounds hT.le l).1).le
  have htime (x) := grid_time_identity hh (fun i => a i x) (hf x) N (hend x)
  let d (i : ℕ) (x : E n) := (a (i + 1) x - a i x) * f i x
  have hi' (i) : IntegrableOn (d i) M.Ω := by
    simp only [d, sub_mul]
    exact (hi (i + 1) i).sub (hi i i)
  have hsum (i) : (tr.u (i + 1)).moment c (f i) - (tr.u i).moment c (f i) =
      ∫ x in M.Ω, d i x := by
    simp only [d, sub_mul, integral_sub (hi (i + 1) i) (hi i i), State.moment, a, f]
  have htime' (x) : (∑ i ∈ Finset.range N, d i x) =
      -(∫ t in Ioo 0 U, F.density true c l (x, t) * D (x, t)) - a 0 x * ψ x 0 := htime x
  unfold IntegrableOn at hint
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint ⊢
  have hin := hint.integral_prod_left
  have hz' := (tr.u 0).integrable_moment c (slice_smooth hψ 0).contDiffOn
  change (∑ i ∈ Finset.range N, ((tr.u (i + 1)).moment c (f i) - (tr.u i).moment c (f i))) =
    -(∫ z, F.density true c l z * D z ∂(volume.restrict M.Ω).prod (volume.restrict (Ioo 0 U))) -
      (tr.u 0).moment c (fun x => ψ x 0)
  simp_rw [hsum]
  rw [← integral_finsetSum _ (fun i _ => hi' i), integral_prod _ hint]
  simp_rw [htime']
  have hneg : IntegrableOn (fun x => -(∫ t in Ioo 0 U, F.density true c l (x, t) * D (x, t)))
      M.Ω := hin.neg
  rw [integral_sub hneg hz', integral_neg]
  rfl

private lemma rhs_integral (hψ : IsTestFunction T ψ) (c : Component) (l N : ℕ) :
    (∫ z in M.Ω ×ˢ Ioo 0 (N * F.h l), F.sampled c ψ l z) =
      ∑ j ∈ Finset.range N, F.h l * ∫ x in M.Ω,
        (F.path l).rhs c j (fun x => ψ x (j * F.h l)) x := by
  exact (grid_space_integral M.open_domain (F.path l).step.pos
    (f := fun j => (F.path l).rhs c j (fun x => ψ x (j * F.h l)))
    (fun j => (F.path l).rhs_integrable c j (slice_smooth hψ _).contDiffOn) N).2

private lemma shorten (hψ : IsTestFunction T ψ) (c : Component) :
    ∀ᶠ l in atTop, ∀ z ∈ (M.Ω ×ˢ Ioo 0 (F.count T l * F.h l)) \ (M.Ω ×ˢ Ioo 0 T),
      F.density true c l z * deriv (ψ z.1) z.2 = 0 ∧ F.sampled c ψ l z = 0 := by
  obtain ⟨S, hS, hz⟩ := hψ.2
  filter_upwards [F.mesh.eventually (gt_mem_nhds (sub_pos.mpr hS))] with l hl
  intro z hz'
  have ht : T ≤ z.2 := le_of_not_gt fun h => hz'.2 ⟨hz'.1.1, hz'.1.2.1, h⟩
  have hd : ψ z.1 =ᶠ[𝓝 z.2] fun _ => 0 :=
    (eventually_gt_nhds (hS.trans_le ht)).mono fun _ h => hz _ _ h.le
  have hh := (F.path l).step.pos
  have hj := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (z.2 / F.h l))
  change F.h l < T - S at hl
  have he : (fun x => ψ x (⌊z.2 / F.h l⌋₊ * F.h l)) = fun _ => 0 :=
    funext fun x => hz x _ (by linarith only [hl, ht, hj])
  have hconst : fderivWithin ℝ (fun _ : E n => (0 : ℝ)) (closure M.Ω) = 0 := fderivWithin_const _
  constructor
  · rw [hd.deriv_eq, deriv_const, mul_zero]
  · simp only [sampled, he, congrFun he z.1, Trajectory.rhs, State.testRhs, dx, hconst,
      Pi.zero_apply, zero_apply, mul_zero, Finset.sum_const_zero, ite_self, sub_zero]

/-- For every component and admissible space-time test, the weak identity with frozen right
hand side holds up to `defect` on all sufficiently fine grids of a positive time horizon. -/
theorem discrete_test (hT : 0 < T) (hψ : IsTestFunction T ψ) (c : Component) :
    ∀ᶠ l in atTop, -(∫ z, F.density true c l z * deriv (ψ z.1) z.2 ∂M.cylinder T) -
        ((F.path l).u 0).moment c (fun x => ψ x 0) =
      (∫ z, F.sampled c ψ l z ∂M.cylinder T) + F.defect T c ψ l := by
  filter_upwards [F.shorten hψ c] with l hl
  have hsub : M.Ω ×ˢ Ioo 0 T ⊆ M.Ω ×ˢ Ioo 0 (F.count T l * F.h l) :=
    prod_mono subset_rfl (Ioo_subset_Ioo_right (F.count_bounds hT.le l).1.le)
  have hmeas := M.open_domain.measurableSet.prod
    (measurableSet_Ioo (a := (0 : ℝ)) (b := F.count T l * F.h l))
  have h₁ := F.time_integral hT hψ c l
  have h₂ := F.rhs_integral hψ c l (F.count T l)
  dsimp only at h₁
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hsub (fun z hz => (hl z hz).1)] at h₁
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hsub (fun z hz => (hl z hz).2)] at h₂
  unfold cylinder defect Trajectory.error
  rw [Finset.sum_sub_distrib, h₁, h₂]
  ring

end Approximation

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel
