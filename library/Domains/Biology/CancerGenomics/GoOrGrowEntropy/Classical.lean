/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Collar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Upper bounds for the classical regularizations

Test the two scalar diffusion equations with a smooth monotone function of the excess over the
proposed bound. Its primitive has nonincreasing integral and vanishes at and below the bound.
The remaining estimate follows by integrating the migrating equation and using zero normal flux.
-/

open MeasureTheory Real Filter Set Topology
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

@[expose] public section

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

variable {n : ℕ} (M : EntropyModel n) {u : E n → ℝ → ℝ} {t ε A : ℝ}

private lemma slice {f : E n × ℝ → ℝ} (hf : ContinuousOn f (closure M.Ω ×ˢ Ici 0))
    (ht : 0 ≤ t) : ContinuousOn (fun x => f (x, t)) (closure M.Ω) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, ht⟩

private lemma time_integral {Φ d : ℝ → ℝ} (hu : IsC21 M.Ω u)
    (hΦ : ∀ s, HasDerivAt Φ (d s) s) (hd : Continuous d) :
    ContinuousOn (fun s => ∫ x in M.Ω, Φ (u x s)) (Ici 0) ∧ ∀ s, 0 < s →
      IntegrableOn (fun x => d (u x s) * deriv (u x) s) M.Ω ∧
        HasDerivAt (fun r => ∫ x in M.Ω, Φ (u x r))
          (∫ x in M.Ω, d (u x s) * deriv (u x) s) s := by
  have hp : Continuous Φ := continuous_iff_continuousAt.mpr fun s => (hΦ s).continuousAt
  let V := fun z : E n × ℝ => Φ (u z.1 z.2)
  let D := fun z : E n × ℝ => d (u z.1 z.2) * derivWithin (u z.1) (Ici 0) z.2
  have hv : ContinuousOn V (closure M.Ω ×ˢ Ici 0) := hp.comp_continuousOn hu.1
  have hD : ContinuousOn D (closure M.Ω ×ˢ Ici 0) :=
    (hd.comp_continuousOn hu.1).mul hu.2.2.2.2.2
  have hμ : IsFiniteMeasure (volume.restrict M.Ω) :=
    isFiniteMeasure_restrict.mpr M.domain.2.2.2.1.measure_lt_top.ne
  have hi (s : ℝ) (hs : 0 ≤ s) := M.on_domain (M.slice hv hs)
  have bound (f : E n × ℝ → ℝ) (hf : ContinuousOn f (closure M.Ω ×ˢ Ici 0)) (s : ℝ) :
      ∃ B : ℝ, ∀ x ∈ M.Ω, ∀ r ∈ Icc 0 (s + 1), ‖f (x, r)‖ ≤ B := by
    have hc := M.domain.2.2.2.1.isCompact_closure.prod (isCompact_Icc (a := 0) (b := s + 1))
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
      (hf.mono (prod_mono subset_rfl Icc_subset_Ici_self))
    exact ⟨B, fun x hx r hr => hB (x, r) ⟨subset_closure hx, hr⟩⟩
  constructor
  · intro s hs
    obtain ⟨B, hB⟩ := bound V hv s
    have hc : ContinuousOn (fun t => ∫ x in M.Ω, Φ (u x t)) (Icc 0 (s + 1)) := by
      apply continuousOn_of_dominated (bound := fun _ => B)
      · exact fun t ht => (hi t ht.1).aestronglyMeasurable
      · exact fun t ht => ae_restrict_of_forall_mem M.open_domain.measurableSet
          fun x hx => hB x hx t ht
      · exact integrable_const _
      · apply ae_restrict_of_forall_mem M.open_domain.measurableSet
        intro x hx
        exact hv.comp (continuousOn_const.prodMk continuousOn_id) fun r hr =>
          ⟨subset_closure hx, hr.1⟩
    apply (hc s ⟨hs, (lt_add_one _).le⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one s)))
  intro s hs
  obtain ⟨B, hB⟩ := bound D hD s
  have he (x) (r : ℝ) (hr : 0 < r) : D (x, r) = d (u x r) * deriv (u x) r := by
    rw [show D (x, r) = d (u x r) * derivWithin (u x) (Ici 0) r from rfl,
      derivWithin_of_mem_nhds (Ici_mem_nhds hr)]
  have hds : IntegrableOn (fun x => d (u x s) * deriv (u x) s) M.Ω :=
    (M.on_domain (M.slice hD hs.le)).congr_fun (fun x _ => he x _ hs) M.open_domain.measurableSet
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict M.Ω)
    (F := fun t x => Φ (u x t)) (F' := fun t x => d (u x t) * deriv (u x) t)
    (bound := fun _ => B) (Ioo_mem_nhds hs (lt_add_one s))
    ((eventually_gt_nhds hs).mono fun r hr => (hi r hr.le).aestronglyMeasurable)
    (hi s hs.le) hds.aestronglyMeasurable ?_ (integrable_const _) ?_)
  · apply ae_restrict_of_forall_mem M.open_domain.measurableSet
    intro x hx r hr
    rw [← he x r hr.1]
    exact hB x hx r (Ioo_subset_Icc_self hr)
  · apply ae_restrict_of_forall_mem M.open_domain.measurableSet
    intro x hx r hr
    exact (hΦ _).comp r ((hu.2.2.2.2.1 x (subset_closure hx)).hasDerivAt (Ici_mem_nhds hr.1))

private lemma dx_smooth {f : E n → ℝ} (hf : ContDiffOn ℝ 2 f (closure M.Ω)) (i : Fin n) :
    ContDiffOn ℝ 1 (M.dx f i) (closure M.Ω) :=
  (hf.fderivWithin M.domain.uniqueDiffOn_closure (by norm_num :
    (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffOn_const

private lemma dx_interior (f : E n → ℝ) (i : Fin n) {x : E n} (hx : x ∈ M.Ω) :
    M.dx f i x = partialDeriv i f x := by
  rw [dx, partialDeriv, fderivWithin_of_mem_nhds (mem_of_superset
    (M.open_domain.mem_nhds hx) subset_closure)]

private lemma div_interior (f g : Fin n → E n → ℝ) (he : ∀ i, EqOn (f i) (g i) M.Ω)
    {x : E n} (hx : x ∈ M.Ω) : M.divField f x = ∑ i, partialDeriv i (g i) x := by
  apply Finset.sum_congr rfl
  intro i _
  have h : f i =ᶠ[𝓝 x] g i := (M.open_domain.eventually_mem hx).mono fun _ hy => he i hy
  rw [M.dx_interior _ _ hx, partialDeriv, partialDeriv, h.fderiv_eq]

namespace Excess

private noncomputable def primitive (A s : ℝ) := ∫ y in (0 : ℝ)..(s - A), smoothTransition y

private lemma prime (A s : ℝ) : HasDerivAt (primitive A) (smoothTransition (s - A)) s := by
  have hc := smoothTransition.continuous
  have he := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (s - A))
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd := he.comp s ((hasDerivAt_id' s).sub_const A)
  rw [mul_one] at hd
  exact hd

private lemma zero {s : ℝ} (h : s ≤ A) : primitive A s = 0 := by
  have he : EqOn smoothTransition (fun _ => 0) (uIcc 0 (s - A)) := by
    rw [uIcc_of_ge (sub_nonpos.mpr h)]
    exact fun _ hx => smoothTransition.zero_of_nonpos hx.2
  exact (intervalIntegral.integral_congr he).trans intervalIntegral.integral_zero

private lemma positive {s : ℝ} (h : A < s) : 0 < primitive A s :=
  intervalIntegral.integral_pos (sub_pos.mpr h) smoothTransition.continuous.continuousOn
    (fun x _ => smoothTransition.nonneg x)
    ⟨_, right_mem_Icc.mpr (sub_nonneg.mpr h.le), smoothTransition.pos_of_pos (sub_pos.mpr h)⟩

private lemma nonneg (A s : ℝ) : 0 ≤ primitive A s := by
  rcases le_or_gt s A with h | h
  · exact (zero h).ge
  · exact (positive h).le

private noncomputable def flux (A : ℝ) (f : E n → ℝ) (i : Fin n) (x : E n) :=
  smoothTransition (f x - A) * M.dx f i x

private lemma flux_smooth {f : E n → ℝ} (hf : ContDiffOn ℝ 2 f (closure M.Ω)) (i : Fin n) :
    ContDiffOn ℝ 1 (flux M A f i) (closure M.Ω) := by
  have hc : ContDiffOn ℝ 1 f (closure M.Ω) := hf.of_le (by norm_num)
  exact ((smoothTransition.contDiff (n := 1)).comp_contDiffOn
    (hc.sub contDiffOn_const)).mul (M.dx_smooth hf i)

private lemma normal {f : E n → ℝ} {x : E n} (hz : normalDeriv M.Ω M.ρ f x = 0) :
    M.normalField (flux M A f) x = 0 := by
  unfold normalField flux
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [show (∑ i, M.dx f i x * partialDeriv i M.ρ x) = 0 from
    (M.normal_gradient f x).trans hz, mul_zero]

private lemma div_le {f : E n → ℝ} (hf : ContDiffOn ℝ 2 f (closure M.Ω)) {x : E n}
    (hx : x ∈ M.Ω) : smoothTransition (f x - A) * (∑ i, partialDeriv i (partialDeriv i f) x) ≤
      M.divField (flux M A f) x := by
  have hc : ContDiffOn ℝ 1 f (closure M.Ω) := hf.of_le (by norm_num)
  have he := M.div_interior (M.dx f) (fun i => partialDeriv i f)
    (fun i _ hy => M.dx_interior f i hy) hx
  rw [← he]
  unfold divField
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := M.hasFDerivAt_interior hc hx
  have h₂ := M.hasFDerivAt_interior (M.dx_smooth hf i) hx
  have h₃ := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (f x - A)).hasDerivAt.comp_hasFDerivAt x (h₁.sub_const A)
  have heq := ((h₃.mul h₂).hasFDerivWithinAt.fderivWithin
    (M.domain.uniqueDiffOn_closure x (subset_closure hx)))
  have hd := congrArg (fun L : E n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) heq
  change M.dx (flux M A f i) i x = smoothTransition (f x - A) * M.dx (M.dx f i) i x +
    M.dx f i x * (deriv smoothTransition (f x - A) * M.dx f i x) at hd
  rw [hd]
  exact le_add_of_nonneg_right (by
    rw [mul_left_comm, ← sq]
    exact mul_nonneg smoothTransition.monotone.deriv_nonneg (sq_nonneg _))

private lemma upper {f : E n → ℝ} (hf : ContinuousOn f (closure M.Ω))
    (h : (∫ x in M.Ω, primitive A (f x)) ≤ 0) : ∀ x ∈ closure M.Ω, f x ≤ A := by
  have hc : Continuous (primitive A) := continuous_iff_continuousAt.mpr fun s =>
    (prime A s).continuousAt
  have hp := hc.comp_continuousOn hf
  have hz := le_antisymm h (integral_nonneg fun _ => nonneg _ _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => nonneg A (f x)) (M.on_domain hp)).mp hz
  have he := Measure.eqOn_open_of_ae_eq hae M.open_domain (hp.mono subset_closure)
    continuousOn_const
  have h' := he.of_subset_closure hp continuousOn_const subset_closure subset_rfl
  intro x hx
  exact le_of_not_gt fun hgt => (positive hgt).ne' (h' hx)

end Excess

/-- Let a scalar field of class `IsC21` have initial upper bound `A` on the open domain and
zero normal derivative on the boundary at every positive time. If its time derivative in the
domain at positive times is at most `ε` times its Laplacian wherever its value exceeds `A`,
for a constant `ε ≥ 0`, then the field is at most `A` on the closure at all times `t ≥ 0`. -/
theorem neumann_upper (hu : IsC21 M.Ω u) (hε : 0 ≤ ε)
    (hi : ∀ x ∈ M.Ω, u x 0 ≤ A)
    (hz : ∀ x ∈ frontier M.Ω, ∀ s, 0 < s → normalDeriv M.Ω M.ρ (fun y => u y s) x = 0)
    (he : ∀ x ∈ M.Ω, ∀ s, 0 < s → A < u x s → deriv (u x) s ≤
      ε * ∑ i, partialDeriv i (partialDeriv i (fun y => u y s)) x)
    (ht : 0 ≤ t) : ∀ x ∈ closure M.Ω, u x t ≤ A := by
  let Y := fun s => ∫ x in M.Ω, Excess.primitive A (u x s)
  obtain ⟨hc, hd⟩ := M.time_integral hu (Excess.prime A)
    (smoothTransition.continuous.comp (continuous_id.sub continuous_const))
  have hanti : AntitoneOn Y (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hc
    · rw [interior_Ici]
      exact fun s hs => (hd s hs).2.differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro s hs
    have hf := hu.2.1 s (le_of_lt hs)
    have hflux := Excess.flux_smooth M (A := A) hf
    have hzero := M.zero_flux hflux (fun x hx => Excess.normal M (hz x hx s hs))
    rw [(hd s hs).2.deriv]
    apply le_trans (b := ∫ x in M.Ω, ε * M.divField (Excess.flux M A (fun y => u y s)) x)
    · apply setIntegral_mono_on (hd s hs).1 ((M.on_domain (M.div_continuous hflux)).const_mul ε)
        M.open_domain.measurableSet
      intro x hx
      apply le_trans _ (mul_le_mul_of_nonneg_left (Excess.div_le M (A := A) hf hx) hε)
      rw [mul_left_comm ε]
      rcases le_or_gt (u x s) A with h | h
      · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (he x hx s hs h) (smoothTransition.nonneg _)
    · rw [integral_const_mul, hzero, mul_zero]
  apply Excess.upper M (M.slice hu.1 ht)
  apply (hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht).trans
  exact le_of_eq (setIntegral_eq_zero_of_forall_eq_zero fun x hx => Excess.zero (hi x hx))

section Regularized

variable {θ : ℝ} {m₀ε : ℝ → E n → ℝ} {m p v : E n → ℝ → ℝ}

private lemma p_sign {a b c : ℝ} (ha : 0 < a) (hb : M.A < b) (hc : 0 < c) :
    M.P.μ * b * (1 - (a + b) - M.P.η₁ * c) - M.P.lam * b + M.P.γ * a ≤ 0 := by
  have hμ := M.P.μ_pos
  have hb' := (pBound_pos M.P M.Ω M.p₀ε).trans hb
  have h₁ : 1 - M.P.lam / M.P.μ ≤ b :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hb.le
  have h₂ : M.P.γ / M.P.μ ≤ b := (le_max_right _ _).trans hb.le
  have h₃ := (le_div_iff₀ hμ).mp (show 1 - b ≤ M.P.lam / M.P.μ by linarith only [h₁])
  have h₄ := (div_le_iff₀ hμ).mp h₂
  linarith only [mul_le_mul_of_nonneg_left h₃ hb'.le, mul_le_mul_of_nonneg_left h₄ ha.le,
    mul_nonneg (mul_nonneg (mul_nonneg hμ.le hb'.le) M.P.η₁_pos.le) hc.le]

private lemma v_sign {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : M.L < c) :
    -M.P.α * a * c - M.P.β * b * c + M.P.μv * c * (1 - c) ≤ 0 := by
  have h₁ := (one_le_vBound _ _).trans hc.le
  have hc' := zero_le_one.trans h₁
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg M.P.μv_pos.le hc') (sub_nonpos.mpr h₁)
  linarith only [h₂, mul_nonneg (mul_nonneg M.P.α_pos.le ha.le) hc',
    mul_nonneg (mul_nonneg M.P.β_pos.le hb.le) hc']

private noncomputable def spatialFlux (m p v : E n → ℝ) (i : Fin n) (x : E n) : ℝ :=
  M.D (m x) (p x) (v x) * M.dx m i x - M.P.c₁ * v x / (1 + v x) * m x * M.dx v i x +
    M.P.c₂ * m x * M.dx p i x

private lemma flux_regular {m p v : E n → ℝ} (hm : ContDiffOn ℝ 2 m (closure M.Ω))
    (hp : ContDiffOn ℝ 2 p (closure M.Ω)) (hv : ContDiffOn ℝ 2 v (closure M.Ω))
    (h : ∀ x ∈ closure M.Ω, 0 < m x ∧ 0 < p x ∧ 0 < v x) (i : Fin n) :
    ContDiffOn ℝ 1 (M.spatialFlux m p v i) (closure M.Ω) := by
  have m₁ := hm.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have p₁ := hp.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have v₁ := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hD : ContDiffOn ℝ 1 (fun x => M.D (m x) (p x) (v x)) (closure M.Ω) :=
    (M.diffusion.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).comp
      (m₁.prodMk (p₁.prodMk v₁)) (fun x hx =>
        ⟨(h x hx).1.le, (h x hx).2.1.le, (h x hx).2.2.le⟩)
  have hb : ContDiffOn ℝ 1 (fun x => M.P.c₁ * v x / (1 + v x)) (closure M.Ω) :=
    (contDiffOn_const.mul v₁).div (contDiffOn_const.add v₁) fun x hx =>
      (add_pos one_pos (h x hx).2.2).ne'
  exact ((hD.mul (M.dx_smooth hm i)).sub ((hb.mul m₁).mul (M.dx_smooth hv i))).add
    ((contDiffOn_const.mul m₁).mul (M.dx_smooth hp i))

private lemma flux_zero {m p v : E n → ℝ} {x : E n}
    (h : normalDeriv M.Ω M.ρ m x = 0 ∧ normalDeriv M.Ω M.ρ p x = 0 ∧
      normalDeriv M.Ω M.ρ v x = 0) :
    M.normalField (M.spatialFlux m p v) x = 0 := by
  have he (u : E n → ℝ) : (∑ i, M.dx u i x * partialDeriv i M.ρ x) =
      normalDeriv M.Ω M.ρ u x := M.normal_gradient u x
  unfold normalField spatialFlux
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum, he, h.1, h.2.1, h.2.2, mul_zero, sub_zero, add_zero]

private lemma flux_identity (m p v : E n → ℝ) {x : E n} (hx : x ∈ M.Ω) :
    M.divField (M.spatialFlux m p v) x =
      ∑ i, partialDeriv i (fun y => M.D (m y) (p y) (v y) * partialDeriv i m y -
        M.P.c₁ * v y / (1 + v y) * m y * partialDeriv i v y +
        M.P.c₂ * m y * partialDeriv i p y) x := by
  apply M.div_interior _ _ _ hx
  intro i y hy
  rw [spatialFlux, M.dx_interior _ _ hy, M.dx_interior _ _ hy, M.dx_interior _ _ hy]

private lemma mass_inequality
    (hs : IsClassicalSolutionReg M.Ω M.ρ M.P M.D θ ε (m₀ε ε) (M.p₀ε ε) (M.v₀ε ε) m p v)
    (hε : 0 < ε) (ht : 0 < t)
    (hpos : ∀ x ∈ closure M.Ω, 0 < m x t ∧ 0 < p x t ∧ 0 < v x t)
    (hp : ∀ x ∈ closure M.Ω, p x t ≤ M.A) (hi : IntegrableOn (fun x => deriv (m x) t) M.Ω) :
    (∫ x in M.Ω, deriv (m x) t) ≤ M.P.lam * M.A * (volume M.Ω).toReal -
      M.P.γ * ∫ x in M.Ω, m x t := by
  let f := M.spatialFlux (fun y => m y t) (fun y => p y t) (fun y => v y t)
  have hf : ∀ i, ContDiffOn ℝ 1 (f i) (closure M.Ω) := M.flux_regular
    (hs.1.2.1 t ht.le) (hs.2.1.2.1 t ht.le) (hs.2.2.1.2.1 t ht.le) hpos
  have hz := M.zero_flux hf fun x hx => M.flux_zero (hs.2.2.2.2.1 x hx t ht)
  have hD := M.on_domain (M.div_continuous hf)
  have hμ : IsFiniteMeasure (volume.restrict M.Ω) :=
    isFiniteMeasure_restrict.mpr M.domain.2.2.2.1.measure_lt_top.ne
  have hA : IntegrableOn (fun _ => M.P.lam * M.A) M.Ω := integrable_const _
  have hm : IntegrableOn (fun x => m x t) M.Ω := M.on_domain (M.slice hs.1.1 ht.le)
  have hj : IntegrableOn (fun x => M.divField f x + M.P.lam * M.A) M.Ω := hD.add hA
  apply le_trans (b := ∫ x in M.Ω, M.divField f x + M.P.lam * M.A - M.P.γ * m x t)
  · apply setIntegral_mono_on hi (hj.sub (hm.const_mul _)) M.open_domain.measurableSet
    intro x hx
    rw [(hs.2.2.2.1 x hx t ht).1]
    dsimp only [Pi.sub_apply, f]
    rw [M.flux_identity _ _ _ hx]
    linarith only [mul_nonneg hε.le (Real.rpow_nonneg (hpos x (subset_closure hx)).1.le θ),
      mul_le_mul_of_nonneg_left (hp x (subset_closure hx)) M.P.lam_pos.le]
  · rw [integral_sub hj (hm.const_mul _), integral_add hD hA, hz, zero_add, setIntegral_const,
      smul_eq_mul, integral_const_mul, Measure.real, mul_comm (volume M.Ω).toReal]

/-- For an entropy model, suppose the initial proliferating and tissue values on `Ω` and the
initial migrating masses are bounded above over parameters in `(0,1)`. For any `ε ∈ (0,1)` and
real exponent, every classical regularized solution with those initial data that is positive
on the closure for all nonnegative times satisfies `p ≤ A` and `v ≤ L` on the closure and the
migrating mass bound `massBound` at all nonnegative times. -/
theorem classical_bounds
    (hpb : BddAbove {y | ∃ a ∈ Ioo (0 : ℝ) 1, ∃ x ∈ M.Ω, M.p₀ε a x = y})
    (hvb : BddAbove {y | ∃ a ∈ Ioo (0 : ℝ) 1, ∃ x ∈ M.Ω, M.v₀ε a x = y})
    (hmb : BddAbove {y | ∃ a ∈ Ioo (0 : ℝ) 1, ∫ x in M.Ω, m₀ε a x = y})
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hs : IsClassicalSolutionReg M.Ω M.ρ M.P M.D θ ε (m₀ε ε) (M.p₀ε ε) (M.v₀ε ε) m p v)
    (hpos : ∀ x ∈ closure M.Ω, ∀ s : ℝ, 0 ≤ s → 0 < m x s ∧ 0 < p x s ∧ 0 < v x s)
    (ht : 0 ≤ t) : (∀ x ∈ closure M.Ω, p x t ≤ M.A ∧ v x t ≤ M.L) ∧
      (∫ x in M.Ω, m x t) ≤ massBound M.P M.Ω M.p₀ε m₀ε := by
  obtain ⟨hm, hp, hv, he, hz, hi⟩ := hs
  have h₁ (s : ℝ) (hs' : 0 ≤ s) : ∀ x ∈ closure M.Ω, p x s ≤ M.A := by
    apply M.neumann_upper hp hε.1.le _ _ _ hs'
    · intro x hx
      rw [(hi x (subset_closure hx)).2.1]
      exact le_pBound _ hpb hε hx
    · exact fun x hx r hr => (hz x hx r hr).2.1
    · intro x hx r hr h
      obtain ⟨h₀, _, hv'⟩ := hpos x (subset_closure hx) r hr.le
      rw [(he x hx r hr).2.1]
      linarith only [M.p_sign h₀ h hv']
  have h₂ : ∀ x ∈ closure M.Ω, v x t ≤ M.L := by
    apply M.neumann_upper hv hε.1.le _ _ _ ht
    · intro x hx
      rw [(hi x (subset_closure hx)).2.2]
      exact le_vBound hvb hε hx
    · exact fun x hx r hr => (hz x hx r hr).2.2
    · intro x hx r hr h
      obtain ⟨h₀, hp', _⟩ := hpos x (subset_closure hx) r hr.le
      rw [(he x hx r hr).2.2]
      linarith only [M.v_sign h₀ hp' h]
  refine ⟨fun x hx => ⟨h₁ t ht x hx, h₂ x hx⟩, ?_⟩
  have htime := M.time_integral (Φ := fun x => x) (d := fun _ => 1) hm
    (fun s => hasDerivAt_id' s) continuous_const
  simp only [one_mul] at htime
  apply mass_le_massBound M.P (M := fun s => ∫ x in M.Ω, m x s)
    (M' := fun s => ∫ x in M.Ω, deriv (m x) s) hmb hε _ htime.1
    (fun s hs' => (htime.2 s hs').2) _ ht
  · exact setIntegral_congr_fun M.open_domain.measurableSet fun x hx => (hi x (subset_closure hx)).1
  · intro s hs'
    exact M.mass_inequality (m₀ε := m₀ε) (θ := θ) (p := p) (v := v)
      ⟨hm, hp, hv, he, hz, hi⟩ hε.1 hs' (fun x hx => hpos x hx s hs'.le) (h₁ s hs'.le)
      (htime.2 s hs').1

end Regularized

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel
