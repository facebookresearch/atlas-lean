/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Control.Barbalat
import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Scalar model-reference adaptive tracking

Subtracting the reference equation removes the discontinuous input from the tracking-error
equation. A quadratic energy traps the resulting continuous system in a compact set and
its dissipation gives convergence by Barbălat’s lemma.
-/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace WantedExt.Analysis.ScalarModelReferenceAdaptiveTrackingWanted

/-- Piecewise continuity on nonnegative times: finitely many possible discontinuities on
each compact interval, with finite left limits at positive times and finite right limits
at nonnegative times. Values at discontinuities need not equal either limit. -/
def PiecewiseContinuousOnNonneg (r : ℝ → ℝ) : Prop :=
  (∀ T : ℝ, 0 < T → ∃ s : Set ℝ, s.Finite ∧ ContinuousOn r (Icc 0 T \ s)) ∧
    (∀ t : ℝ, 0 < t → ∃ l : ℝ, Tendsto r (𝓝[<] t) (𝓝 l)) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ l : ℝ, Tendsto r (𝓝[>] t) (𝓝 l))

/-- The scalar model-reference adaptive feedback `u = -θhat * x - a_m * x + r`: given the
model rate `a_m`, the reference `r`, the plant state `x` and the parameter estimate `θhat`,
the input applied at time `t` is `-θhat t * x t - a_m * x t + r t`. -/
def scalarMRACControl (a_m : ℝ) (r x θhat : ℝ → ℝ) (t : ℝ) : ℝ :=
  -θhat t * x t - a_m * x t + r t

/-- A Carathéodory solution of the plant, reference model and adaptation law with the
specified initial values `x₀`, `xm₀` and `θhat₀`. For every `t` with `0 ≤ t`, the
trajectories `x`, `xm` and `θhat` are absolutely continuous on `[0, t]`, the three
right-hand sides `θ * x + u`, `-a_m * xm + r` and `γ * x * (x - xm)` are interval integrable
on `[0, t]`, and the integral equations `x t = x₀ + ∫ s in (0 : ℝ)..t, θ * x s + u s`,
`xm t = xm₀ + ∫ s in (0 : ℝ)..t, -a_m * xm s + r s` and
`θhat t = θhat₀ + ∫ s in (0 : ℝ)..t, γ * x s * (x s - xm s)` hold, where `u` is
`scalarMRACControl a_m r x θhat`. Regularity and integrability are local to nonnegative
times. -/
def IsScalarMRACSolution (θ a_m γ : ℝ) (r : ℝ → ℝ) (x₀ xm₀ θhat₀ : ℝ)
    (x xm θhat : ℝ → ℝ) : Prop :=
  let u := scalarMRACControl a_m r x θhat
  ∀ t : ℝ, 0 ≤ t →
    AbsolutelyContinuousOnInterval x 0 t ∧
    AbsolutelyContinuousOnInterval xm 0 t ∧
    AbsolutelyContinuousOnInterval θhat 0 t ∧
    IntervalIntegrable (fun s => θ * x s + u s) volume 0 t ∧
    IntervalIntegrable (fun s => -a_m * xm s + r s) volume 0 t ∧
    IntervalIntegrable (fun s => γ * x s * (x s - xm s)) volume 0 t ∧
    x t = x₀ + ∫ s in (0 : ℝ)..t, θ * x s + u s ∧
    xm t = xm₀ + ∫ s in (0 : ℝ)..t, -a_m * xm s + r s ∧
    θhat t = θhat₀ + ∫ s in (0 : ℝ)..t, γ * x s * (x s - xm s)

open scoped NNReal
open MathlibExt.Analysis.ODE MathlibExt.Biology.Dynamics.FeedForwardLoop

-- Keep the integrability witness alongside the integral identity when adding and subtracting
-- trajectories. In particular, cancellation never requires pointwise derivatives of the input.
private def Evolves (x : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → IntervalIntegrable f volume 0 t ∧ x t = c + ∫ s in (0 : ℝ)..t, f s

private theorem Evolves.initial {x f c} (h : Evolves x c f) : x 0 = c := by
  simpa using (h 0 le_rfl).2

private theorem Evolves.ac {x f c} (h : Evolves x c f) {t : ℝ} (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval x 0 t := by
  have hc := (LipschitzWith.const (α := ℝ) c).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := 0) (b := t)
  apply (hc.add ((h t ht).1.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  exact (h s hs.1).2.symm

private theorem Evolves.add {x y f g c d} (hx : Evolves x c f) (hy : Evolves y d g) :
    Evolves (fun t => x t + y t) (c + d) (fun t => f t + g t) := by
  intro t ht
  obtain ⟨hf, h₁⟩ := hx t ht
  obtain ⟨hg, h₂⟩ := hy t ht
  exact ⟨hf.add hg, by dsimp only; rw [h₁, h₂, intervalIntegral.integral_add hf hg]; ring⟩

private theorem Evolves.sub {x y f g c d} (hx : Evolves x c f) (hy : Evolves y d g) :
    Evolves (fun t => x t - y t) (c - d) (fun t => f t - g t) := by
  intro t ht
  obtain ⟨hf, h₁⟩ := hx t ht
  obtain ⟨hg, h₂⟩ := hy t ht
  exact ⟨hf.sub hg, by dsimp only; rw [h₁, h₂, intervalIntegral.integral_sub hf hg]; ring⟩

private theorem evolves_const (c : ℝ) : Evolves (fun _ => c) c (fun _ => 0) :=
  fun _ _ => ⟨intervalIntegrable_const, by simp⟩

private theorem Evolves.derivWithin {x f c} (hx : Evolves x c f) {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt x (f s) (Icc 0 T) s := by
  let _ : Fact (s ∈ Icc 0 T) := ⟨hs⟩
  have hd : HasDerivWithinAt (fun u => ∫ t in (0 : ℝ)..u, f t) (f s) (Icc 0 T) s :=
    intervalIntegral.integral_hasDerivWithinAt_right (hx s hs.1).1
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hf s hs)
  exact (hd.const_add c).congr (fun u hu => (hx u hu.1).2) (hx s hs.1).2

private theorem evolves_of_deriv {x f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (f t) t) : Evolves x (x 0) f := by
  intro t ht
  have hi : IntervalIntegrable f volume 0 t :=
    (hf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := x) (fun u hu =>
    hx u (by rw [uIcc_of_le ht] at hu; exact hu.1)) hi]
  ring

private theorem reference_integrable {r : ℝ → ℝ} (hr : PiecewiseContinuousOnNonneg r)
    {R : ℝ} (hR : ∀ t, 0 ≤ t → |r t| ≤ R) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable r volume 0 T := by
  rcases hT.eq_or_lt with rfl | hT
  · exact IntervalIntegrable.refl
  obtain ⟨s, hs, hc⟩ := hr.1 T hT
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2
  have he : Icc 0 T \ s =ᵐ[volume] Icc 0 T := sdiff_null_ae_eq_self (hs.countable.measure_zero _)
  have hm : AEStronglyMeasurable r (volume.restrict (Icc 0 T)) := by
    rw [← Measure.restrict_congr_set he]
    exact hc.aestronglyMeasurable (measurableSet_Icc.diff hs.measurableSet)
  apply Integrable.of_bound hm R
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  exact hR t ht.1

private theorem reference_trajectory {a R : ℝ} (ha : 0 < a) (r : ℝ → ℝ)
    (hr : ∀ t, 0 ≤ t → IntervalIntegrable r volume 0 t) (hR : ∀ t, 0 ≤ t → |r t| ≤ R)
    (c : ℝ) : ∃ m : ℝ → ℝ, Continuous m ∧ Evolves m c (fun t => -a * m t + r t) ∧
      ∀ t, 0 ≤ t → |m t| ≤ |c| + R / a := by
  let z := relaxation a r c
  have hzc (T : ℝ) (hT : 0 ≤ T) : ContinuousOn z (uIcc 0 T) := by
    have hi := (hr T hT).continuousOn_mul
      (show ContinuousOn (fun s : ℝ => Real.exp (a * s)) (uIcc 0 T) by fun_prop)
    have hp :=
      (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc).continuousOn
    exact ((show Continuous (fun t : ℝ => Real.exp (-a * t)) by fun_prop).continuousOn.mul
      (continuousOn_const.add hp)).congr fun t _ => relaxation_eq_exp_mul a r c t
  have hzhalf : ContinuousOn z (Ici 0) := by
    intro t ht
    have hc := hzc (t + 1) (by linarith [mem_Ici.1 ht])
    rw [uIcc_of_le (by linarith [mem_Ici.1 ht] : 0 ≤ t + 1)] at hc
    apply (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t)))
  let m (t : ℝ) := z (max t 0)
  have hm : Continuous m := hzhalf.comp_continuous (continuous_id.max continuous_const)
    (fun t => le_max_right t 0)
  have hmz (t : ℝ) (ht : 0 ≤ t) : m t = z t := by simp [m, max_eq_left ht]
  refine ⟨m, hm, ?_, ?_⟩
  · intro t ht
    refine ⟨((continuous_const.mul hm).intervalIntegrable 0 t).add (hr t ht), ?_⟩
    rw [hmz t ht]
    change relaxation a r c t = _
    rw [relaxation_eq_add_integral c ht (hr t ht)]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [hmz s hs.1]
    dsimp [z]
    ring
  · intro t ht
    have hR₀ := (abs_nonneg (r 0)).trans (hR 0 le_rfl)
    let k (s : ℝ) := Real.exp (-a * (t - s))
    have hk : Continuous k := by dsimp [k]; fun_prop
    have hInt : |∫ s in (0 : ℝ)..t, k s * r s| ≤ R / a := calc
      _ ≤ ∫ s in (0 : ℝ)..t, |k s * r s| := intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ s in (0 : ℝ)..t, k s * R := by
        apply intervalIntegral.integral_mono_on ht ((hr t ht).continuousOn_mul hk.continuousOn).norm
          ((hk.mul continuous_const).intervalIntegrable _ _)
        intro s hs
        change |k s * r s| ≤ k s * R
        rw [abs_mul, abs_of_pos (show 0 < k s from Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hR _ hs.1) (Real.exp_pos _).le
      _ ≤ R / a := by
        rw [intervalIntegral.integral_mul_const,
          MathlibExt.Biology.Biophysics.CompartmentKinetics.integral_exp_neg_mul_sub ha.ne']
        apply (le_div_iff₀ ha).2
        field_simp
        nlinarith [mul_nonneg hR₀ (Real.exp_pos (-(a * t))).le]
    rw [hmz t ht]
    apply (abs_add_le ..).trans (add_le_add ?_ hInt)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg c) (Real.exp_le_one_iff.2 (by nlinarith))

private theorem reference_unique {a c : ℝ} {m n r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hr : IntervalIntegrable r volume 0 T)
    (hm : Evolves m c (fun t => -a * m t + r t))
    (hn : Evolves n c (fun t => -a * n t + r t)) : EqOn m n (Icc 0 T) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hr
  have sol {z : ℝ → ℝ} (hz : Evolves z c (fun t => -a * z t + r t)) :
      Caratheodory.IsSolution ((-a) • ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.id ℝ ℝ) 0 T r c z := by
    apply (Caratheodory.isSolution_iff_integral hT hi).2
    simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using
      And.intro (hz T hT).1 (show ∀ s ∈ Icc 0 T, z s = c + ∫ u in (0 : ℝ)..s, -a * z u + r u
        from fun s hs => (hz s hs.1).2)
  exact Caratheodory.IsSolution.eqOn hT hi (sol hm) (sol hn)

-- The polynomial takes the reference *state*, not its derivative, as an extra argument.
private def field (a g : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (-a * q.2.1 - q.2.2 * (q.2.1 + q.1), g * (q.2.1 + q.1) * q.2.1)

private theorem field_smooth (a g : ℝ) : ContDiff ℝ 1 (field a g) := by
  unfold field
  fun_prop

private def energy (g : ℝ) (z : ℝ × ℝ) := g * z.1 ^ 2 + z.2 ^ 2

private theorem energy_nonneg {g : ℝ} (hg : 0 < g) (z : ℝ × ℝ) : 0 ≤ energy g z := by
  unfold energy
  positivity

private theorem deriv_fst {z : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t : ℝ} (h : HasDerivAt z w t) :
    HasDerivAt (fun u => (z u).1) w.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private theorem deriv_snd {z : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t : ℝ} (h : HasDerivAt z w t) :
    HasDerivAt (fun u => (z u).2) w.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private theorem deriv_energy {z : ℝ → ℝ × ℝ} {a g t v : ℝ}
    (h : HasDerivAt z (field a g (v, z t)) t) :
    HasDerivAt (fun s => energy g (z s)) (-2 * a * g * (z t).1 ^ 2) t := by
  apply ((((deriv_fst h).pow 2).const_mul g).add ((deriv_snd h).pow 2)).congr_deriv
  simp only [field]
  ring

private theorem energy_antitone {S : Set ℝ} (hS : Convex ℝ S) {a g : ℝ}
    (ha : 0 < a) (hg : 0 < g) {z : ℝ → ℝ × ℝ} {m : ℝ → ℝ}
    (hd : ∀ t ∈ S, HasDerivAt z (field a g (m t, z t)) t) :
    AntitoneOn (fun t => energy g (z t)) S := by
  have h t ht := deriv_energy (hd t ht)
  exact antitoneOn_of_hasDerivWithinAt_nonpos hS (HasDerivAt.continuousOn h)
    (fun t ht => (h t (interior_subset ht)).hasDerivWithinAt) (fun t _ => by
      nlinarith only [mul_nonneg (mul_nonneg ha.le hg.le) (sq_nonneg (z t).1)])

private theorem coordinates_bounded {g D : ℝ} (hg : 0 < g) {z : ℝ × ℝ} (h : energy g z ≤ D) :
    |z.1| ≤ Real.sqrt (D / g) ∧ |z.2| ≤ Real.sqrt D := by
  unfold energy at h
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs, le_div_iff₀ hg]
    nlinarith [sq_nonneg z.2]
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith [mul_nonneg hg.le (sq_nonneg z.1)]

private theorem global_error {a g : ℝ} (ha : 0 < a) (hg : 0 < g) {m : ℝ → ℝ}
    (hm : Continuous m) (p : ℝ × ℝ) : ∃ z : ℝ → ℝ × ℝ, z 0 = p ∧
    (∀ t, 0 ≤ t → HasDerivAt z (field a g (m t, z t)) t) ∧
    ∀ t, 0 ≤ t → energy g (z t) ≤ energy g p := by
  let lift (q : ℝ × ℝ × ℝ) := (m q.1, q.2)
  have hlift : Continuous lift := (hm.comp continuous_fst).prodMk continuous_snd
  obtain ⟨I, z, hz, -, h₀, hseg, hd, hexit⟩ :=
    MaximalSolutionWanted.ode_maximal_solution_exit_compact univ (field a g ∘ lift) 0 p
      isOpen_univ trivial (((field_smooth a g).continuous.comp hlift).continuousOn) (by
        intro q _
        obtain ⟨L, s, hs, hL⟩ := (field_smooth a g).locallyLipschitz (lift q)
        refine ⟨L, lift ⁻¹' s, hlift.continuousAt hs, fun t x y hx hy => ?_⟩
        simpa [lift, Prod.dist_eq] using hL.dist_le_mul _ hx.1 _ hy.1)
  have hbound (t : ℝ) (ht : t ∈ I) (ht₀ : 0 ≤ t) : energy g (z t) ≤ energy g p := by
    rw [← hz]
    exact energy_antitone (convex_Icc 0 t) ha hg (m := m)
      (fun u hu => (hd u (hseg 0 h₀ t ht hu)).2) ⟨le_rfl, ht₀⟩ ⟨ht₀, le_rfl⟩ ht₀
  let A := Real.sqrt (energy g p / g)
  let B := Real.sqrt (energy g p)
  let K := Icc (-A) A ×ˢ Icc (-B) B
  have hglobal : Ici 0 ⊆ I := by
    intro b hb
    by_contra hmiss
    obtain ⟨⟨c, hc, hleave⟩, -⟩ := hexit (Icc 0 b ×ˢ K)
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (subset_univ _)
    let t := max c 0
    have ht : t ∈ I := by
      rcases max_cases c 0 with ⟨he, -⟩ | ⟨he, -⟩
      · simpa only [t, he] using hc
      · simpa only [t, he] using h₀
    have ht₀ : 0 ≤ t := le_max_right _ _
    have htb : t ≤ b := by
      by_contra! h
      exact hmiss (hseg 0 h₀ t ht ⟨hb, h.le⟩)
    obtain ⟨he, hφ⟩ := coordinates_bounded hg (hbound t ht ht₀)
    exact hleave t ht (le_max_left _ _) ⟨⟨ht₀, htb⟩, abs_le.1 he, abs_le.1 hφ⟩
  exact ⟨z, hz, fun t ht => (hd t (hglobal ht)).2, fun t ht => hbound t (hglobal ht) ht⟩

private theorem error_unique {a g T : ℝ} {z y : ℝ → ℝ × ℝ} {m : ℝ → ℝ} (hm : Continuous m)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (field a g (m t, z t)) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (field a g (m t, y t)) (Icc 0 T) t)
    (h₀ : y 0 = z 0) : EqOn y z (Icc 0 T) := by
  have hzc : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousWithinAt
  have hyc : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  let K := (fun t => (m t, y t)) '' Icc 0 T ∪ (fun t => (m t, z t)) '' Icc 0 T
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn (hm.continuousOn.prodMk hyc)).union
    (isCompact_Icc.image_of_continuousOn (hm.continuousOn.prodMk hzc))
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    (field_smooth a g).locallyLipschitz.locallyLipschitzOn
  apply ODE_solution_unique_of_mem_Icc_right (v := fun t u => field a g (m t, u))
    (s := fun t => {u | (m t, u) ∈ K}) (K := L) _ hyc _ _ hzc _ _ h₀
  · intro t _
    exact LipschitzOnWith.of_dist_le_mul fun w hw v hv => by
      simpa [Prod.dist_eq] using hL.dist_le_mul (m t, w) hw (m t, v) hv
  · exact fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  · exact fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩
  · exact fun t ht => (hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  · exact fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩

private theorem error_limit {a g M : ℝ} (ha : 0 < a) (hg : 0 < g) {m : ℝ → ℝ}
    (hm : ∀ t, 0 ≤ t → |m t| ≤ M) {z : ℝ → ℝ × ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt z (field a g (m t, z t)) t)
    (hb : ∀ t, 0 ≤ t → energy g (z t) ≤ energy g (z 0)) :
    Tendsto (fun t => (z t).1) atTop (𝓝 0) := by
  let W (t : ℝ) := energy g (z (max t 0))
  have hanti := energy_antitone (convex_Ici 0) ha hg hd
  have hW : Antitone W := fun _ _ h => hanti (le_max_right _ _) (le_max_right _ _)
    (max_le_max h le_rfl)
  have hlim : Tendsto (fun t => energy g (z t)) atTop (𝓝 (⨅ t, W t)) := by
    apply (tendsto_atTop_ciInf hW ⟨0, fun _ ⟨t, he⟩ => he ▸ energy_nonneg hg _⟩).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [W, max_eq_left ht]
  let A := Real.sqrt (energy g (z 0) / g)
  let B := Real.sqrt (energy g (z 0))
  let K := Icc (-M) M ×ˢ (Icc (-A) A ×ˢ Icc (-B) B)
  let slope (q : ℝ × ℝ × ℝ) := 2 * q.2.1 * (field a g q).1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := slope) (by dsimp [slope, field]; fun_prop)
  have hlip : LipschitzOnWith (Real.toNNReal C) (fun t => (z t).1 ^ 2) (Ici 0) := by
    apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t => slope (m t, z t))
    · intro t ht
      apply HasDerivAt.hasDerivWithinAt
      apply ((deriv_fst (hd t ht)).pow 2).congr_deriv
      dsimp [slope]; ring
    · intro t ht
      obtain ⟨he, hp⟩ := coordinates_bounded hg (hb t ht)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
      exact (hC _ ⟨abs_le.mp (hm t ht), abs_le.mp he, abs_le.mp hp⟩).trans (le_max_left _ _)
  have hsq := MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_lipschitzOnWith
    (hlim.div_const (-2 * a * g)) (g := fun t => (z t).1 ^ 2) (fun t ht => by
      apply ((deriv_energy (hd t ht)).div_const _).congr_deriv
      field_simp) hlip
  have habs : Tendsto (fun t => |(z t).1|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.2 habs

private theorem solution_iff {θ a g c d p : ℝ} {r x m k : ℝ → ℝ} :
    IsScalarMRACSolution θ a g r c d p x m k ↔
      Evolves x c (fun t => θ * x t + scalarMRACControl a r x k t) ∧
      Evolves m d (fun t => -a * m t + r t) ∧
      Evolves k p (fun t => g * x t * (x t - m t)) := by
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩ <;>
      obtain ⟨-, -, -, h₁, h₂, h₃, e₁, e₂, e₃⟩ := h t ht
    · exact ⟨h₁, e₁⟩
    · exact ⟨h₂, e₂⟩
    · exact ⟨h₃, e₃⟩
  · rintro ⟨hx, hm, hk⟩ t ht
    exact ⟨hx.ac ht, hm.ac ht, hk.ac ht, (hx t ht).1, (hm t ht).1, (hk t ht).1,
      (hx t ht).2, (hm t ht).2, (hk t ht).2⟩

private theorem reconstruct {θ a g c d p : ℝ} {r m : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hm : Continuous m) (href : Evolves m d (fun t => -a * m t + r t))
    (hz₀ : z 0 = (c - d, p - θ))
    (hd : ∀ t, 0 ≤ t → HasDerivAt z (field a g (m t, z t)) t) :
    IsScalarMRACSolution θ a g r c d p (fun t => (z t).1 + m t) m (fun t => (z t).2 + θ) := by
  have hc : ContinuousOn (fun t => field a g (m t, z t)) (Ici 0) :=
    (field_smooth a g).continuous.comp_continuousOn
      (hm.continuousOn.prodMk (HasDerivAt.continuousOn hd))
  have he := evolves_of_deriv hc.fst (fun t ht => deriv_fst (hd t ht))
  have hp := evolves_of_deriv hc.snd (fun t ht => deriv_snd (hd t ht))
  apply solution_iff.2
  refine ⟨?_, href, ?_⟩
  · convert he.add href using 1
    · simp [hz₀]
    · funext t
      dsimp [field, scalarMRACControl]
      ring
  · convert hp.add (evolves_const θ) using 1
    · simp [hz₀]
    · funext t
      dsimp [field]
      ring

-- Recover a classical error equation even for a competing Carathéodory solution. The two
-- integrable right-hand sides may be subtracted before differentiating their continuous difference.
private theorem competing_error {θ a g c d p : ℝ} {r x m k : ℝ → ℝ} {T : ℝ}
    (h : IsScalarMRACSolution θ a g r c d p x m k) (hT : 0 ≤ T) :
    let y := fun t => (x t - m t, k t - θ)
    y 0 = (c - d, p - θ) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt y (field a g (m t, y t)) (Icc 0 T) t := by
  dsimp only
  obtain ⟨hx, hm, hk⟩ := solution_iff.1 h
  refine ⟨by rw [hx.initial, hm.initial, hk.initial], ?_⟩
  have he : Evolves (fun t => x t - m t) (c - d)
      (fun t => (field a g (m t, x t - m t, k t - θ)).1) := by
    convert hx.sub hm using 1
    funext t
    dsimp [field, scalarMRACControl]
    ring
  have hp : Evolves (fun t => k t - θ) (p - θ)
      (fun t => (field a g (m t, x t - m t, k t - θ)).2) := by
    convert hk.sub (evolves_const θ) using 1
    funext t
    dsimp [field]
    ring
  have hxc := (hx.ac hT).continuousOn
  have hmc := (hm.ac hT).continuousOn
  have hkc := (hk.ac hT).continuousOn
  rw [uIcc_of_le hT] at hxc hmc hkc
  have hfc := (field_smooth a g).continuous.comp_continuousOn
    (hmc.prodMk ((hxc.sub hmc).prodMk (hkc.sub (continuousOn_const (c := θ)))))
  intro t ht
  exact (he.derivWithin hfc.fst ht).prodMk (hp.derivWithin hfc.snd ht)

private theorem reconstructed_unique {θ a g c d p : ℝ} {r m : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hr : ∀ t, 0 ≤ t → IntervalIntegrable r volume 0 t) (hm : Continuous m)
    (href : Evolves m d (fun t => -a * m t + r t)) (hz₀ : z 0 = (c - d, p - θ))
    (hd : ∀ t, 0 ≤ t → HasDerivAt z (field a g (m t, z t)) t)
    {x' m' k' : ℝ → ℝ} (hs : IsScalarMRACSolution θ a g r c d p x' m' k') :
    EqOn x' (fun t => (z t).1 + m t) (Ici 0) ∧ EqOn m' m (Ici 0) ∧
      EqOn k' (fun t => (z t).2 + θ) (Ici 0) := by
  let y (t : ℝ) := (x' t - m' t, k' t - θ)
  have hmm (T : ℝ) (hT : 0 ≤ T) := reference_unique hT (hr T hT) (solution_iff.1 hs).2.1 href
  have heq (T : ℝ) (hT : 0 ≤ T) : y T = z T := by
    obtain ⟨hy₀, hy⟩ := competing_error hs hT
    apply error_unique hm (a := a) (g := g) (T := T) (y := y)
      (fun t ht => (hd t ht.1).hasDerivWithinAt) _ (hy₀.trans hz₀.symm) ⟨hT, le_rfl⟩
    intro t ht
    rw [← hmm T hT ht]
    exact hy t ht
  refine ⟨fun t ht => ?_, fun t ht => hmm t ht ⟨ht, le_rfl⟩, fun t ht => ?_⟩
  · have he : x' t - m' t = (z t).1 := congrArg Prod.fst (heq t ht)
    have hm' := hmm t ht (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
    dsimp only
    linarith
  · have hp : k' t - θ = (z t).2 := congrArg Prod.snd (heq t ht)
    dsimp only
    linarith

private theorem closed_loop_bound {θ a g c d p R : ℝ} {r m : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (ha : 0 < a) (hg : 0 < g) (hR : ∀ t, 0 ≤ t → |r t| ≤ R)
    (hm : ∀ t, 0 ≤ t → |m t| ≤ |d| + R / a)
    (hb : ∀ t, 0 ≤ t → energy g (z t) ≤ energy g (c - d, p - θ)) :
    let x := fun t => (z t).1 + m t
    let k := fun t => (z t).2 + θ
    ∃ C : ℝ, ∀ t, 0 ≤ t → |x t| ≤ C ∧ |m t| ≤ C ∧ |k t| ≤ C ∧
      |scalarMRACControl a r x k t| ≤ C := by
  intro x k
  let D := energy g (c - d, p - θ)
  let M := |d| + R / a
  let X := Real.sqrt (D / g) + M
  let P := Real.sqrt D + |θ|
  let U := P * X + a * X + R
  refine ⟨max (max X M) (max P U), fun t ht => ?_⟩
  obtain ⟨he, hp⟩ := coordinates_bounded hg (hb t ht)
  have hx : |x t| ≤ X := (abs_add_le ..).trans (add_le_add he (hm t ht))
  have hk : |k t| ≤ P := (abs_add_le ..).trans (add_le_add hp le_rfl)
  have hu : |scalarMRACControl a r x k t| ≤ U := calc
    _ ≤ |-(k t) * x t - a * x t| + |r t| := abs_add_le ..
    _ ≤ (|-(k t) * x t| + |a * x t|) + R := add_le_add (abs_sub ..) (hR t ht)
    _ ≤ U := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos ha]
      exact add_le_add (add_le_add (mul_le_mul hk hx (abs_nonneg _) ((abs_nonneg _).trans hk))
        (mul_le_mul_of_nonneg_left hx ha.le)) le_rfl
  exact ⟨hx.trans ((le_max_left ..).trans (le_max_left ..)),
    (hm t ht).trans ((le_max_right ..).trans (le_max_left ..)),
    hk.trans ((le_max_left ..).trans (le_max_right ..)),
    hu.trans ((le_max_right ..).trans (le_max_right ..))⟩

/-- **Scalar model-reference adaptive tracking.** For any constant plant parameter `θ`,
positive model rate `a_m` and adaptation gain `γ`, and bounded piecewise-continuous
reference `r`, every initial triple admits a unique solution on `[0, ∞)`. The plant state,
model state, parameter estimate and control stay bounded, and the tracking error tends
to zero.

The differential equations are read in the integral (Carathéodory) sense: trajectories are locally
absolutely continuous and satisfy the integral equations from zero on each `[0, t]`; equivalently,
the equations hold almost everywhere. The reference may have jumps; the trajectories need not be
differentiable at those times. Uniqueness concerns only nonnegative times. No convergence of the
parameter estimate to `θ` is asserted.

Source: B. Farkas and S.-A. Wegner, *Variations on Barbălat’s lemma*, American Mathematical Monthly
123(8) (2016), https://arxiv.org/abs/1411.1611 (the convergence lemma only). -/
theorem scalar_model_reference_adaptive_tracking
    (θ a_m γ : ℝ) (ha_m : 0 < a_m) (hγ : 0 < γ) (r : ℝ → ℝ)
    (hr : PiecewiseContinuousOnNonneg r)
    (hr_bounded : ∃ R : ℝ, ∀ t : ℝ, 0 ≤ t → |r t| ≤ R)
    (x₀ xm₀ θhat₀ : ℝ) :
    ∃ x xm θhat : ℝ → ℝ,
      IsScalarMRACSolution θ a_m γ r x₀ xm₀ θhat₀ x xm θhat ∧
      (∀ x' xm' θhat' : ℝ → ℝ,
        IsScalarMRACSolution θ a_m γ r x₀ xm₀ θhat₀ x' xm' θhat' →
          EqOn x' x (Ici 0) ∧ EqOn xm' xm (Ici 0) ∧ EqOn θhat' θhat (Ici 0)) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        |x t| ≤ C ∧ |xm t| ≤ C ∧ |θhat t| ≤ C ∧
          |scalarMRACControl a_m r x θhat t| ≤ C) ∧
      Tendsto (fun t => x t - xm t) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hr_bounded
  have hi (t : ℝ) (ht : 0 ≤ t) := reference_integrable hr hR ht
  obtain ⟨m, hm, href, hmB⟩ := reference_trajectory ha_m r hi hR xm₀
  obtain ⟨z, hz, hd, hb⟩ := global_error ha_m hγ hm (x₀ - xm₀, θhat₀ - θ)
  refine ⟨fun t => (z t).1 + m t, m, fun t => (z t).2 + θ, reconstruct hm href hz hd,
    fun _ _ _ hs => reconstructed_unique hi hm href hz hd hs,
    closed_loop_bound ha_m hγ hR hmB hb, ?_⟩
  simpa only [add_sub_cancel_right] using error_limit ha_m hγ hmB hd
    (fun t ht => by rw [hz]; exact hb t ht)

end WantedExt.Analysis.ScalarModelReferenceAdaptiveTrackingWanted
