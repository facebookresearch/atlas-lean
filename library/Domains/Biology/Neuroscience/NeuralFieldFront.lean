/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.Ascoli
import MathlibExt.Analysis.LocallyConvex.SchauderTychonoff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.MeasureTheory.ConvolutionIntegrableBoundedUniform

/-!
# Existence and uniqueness of travelling fronts in a bistable neural field

`WantedExt.Biology.Neuroscience.NeuralFieldFrontWanted.existsUnique_travellingFront`
gives a nonincreasing front connecting the two stable states. Its speed is unique and has
the sign of the integral of the firing rate minus the identity between those states.
The profile is unique up to translation.

The proof constructs profiles on expanding intervals by the Schauder–Tychonoff theorem.
Pinning the middle state at the origin and ruling out a constant limit gives a front on
the line. A sliding argument proves uniqueness. Kernel symmetry gives the integral
identity that determines the sign of the speed.

## References

G. B. Ermentrout and J. B. McLeod, "Existence and uniqueness of travelling waves for a
neural network", Proc. Roy. Soc. Edinburgh Sect. A 123 (1993) 461–478.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.NeuralFieldFrontWanted

open MeasureTheory Filter Topology

/-- Standing hypotheses on the spatial kernel (Ermentrout and McLeod 1993): `w` is nonnegative,
bounded, even and integrable with `∫ w = 1`, and absolutely continuous with an integrable
derivative, written as `w x = w 0 + ∫_0^x w'` for an integrable `w'`. -/
structure IsNeuralKernel (w : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  bounded : ∃ M, ∀ x, |w x| ≤ M
  even : ∀ x, w (-x) = w x
  integrable : Integrable w
  integral_eq_one : ∫ x, w x = 1
  absolutelyContinuous : ∃ w' : ℝ → ℝ, Integrable w' ∧ ∀ x, w x = w 0 + ∫ y in (0 : ℝ)..x, w' y

/-- Standing hypotheses on the firing rate (Ermentrout and McLeod 1993): `f` is `C¹`, and on the
state interval `[u₁, u₃]` it has `f' > 0` and exactly the three fixed points `u₁ < u₂ < u₃`, with
the endpoints stable: `f'(u₁) < 1` and `f'(u₃) < 1`. Nothing is assumed about `f'(u₂)` or about
fixed points outside `[u₁, u₃]`. -/
structure IsBistable (f : ℝ → ℝ) (u₁ u₂ u₃ : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 f
  deriv_pos : ∀ u ∈ Set.Icc u₁ u₃, 0 < deriv f u
  lt₁₂ : u₁ < u₂
  lt₂₃ : u₂ < u₃
  fixed₁ : f u₁ = u₁
  fixed₂ : f u₂ = u₂
  fixed₃ : f u₃ = u₃
  fixed_only : ∀ u ∈ Set.Icc u₁ u₃, f u = u → u = u₁ ∨ u = u₂ ∨ u = u₃
  stable₁ : deriv f u₁ < 1
  stable₃ : deriv f u₃ < 1

/-- `U` is the profile of a **travelling front** with speed `c` from `u₃` to `u₁`: `U` is
nonincreasing, `U(x) → u₃` as `x → -∞` and `U(x) → u₁` as `x → +∞`, and `u(x, t) = U(x - ct)`
solves `u_t = -u + ∫ w(x - y) f(u(y, t)) dy` for all `x, t`. -/
def IsTravellingFront (w f : ℝ → ℝ) (u₁ u₃ c : ℝ) (U : ℝ → ℝ) : Prop :=
  Antitone U ∧ Tendsto U atBot (𝓝 u₃) ∧ Tendsto U atTop (𝓝 u₁) ∧
    ∀ x t, HasDerivAt (fun t => U (x - c * t))
      (-U (x - c * t) + ∫ y, w (x - y) * f (U (y - c * t))) t

open Set

private theorem profile_mem_Icc {w f U : ℝ → ℝ} {a b c : ℝ}
    (hU : IsTravellingFront w f a b c U) (x : ℝ) : U x ∈ Set.Icc a b := by
  refine ⟨le_of_tendsto hU.2.2.1 ?_, ge_of_tendsto hU.2.1 ?_⟩
  · filter_upwards [eventually_ge_atTop x] with y hy using hU.1 hy
  · filter_upwards [eventually_le_atBot x] with y hy using hU.1 hy

private theorem profile_hasDerivAt {w f U : ℝ → ℝ} {a b c : ℝ}
    (hU : IsTravellingFront w f a b c U) (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt U ((U x - ∫ y, w (x - y) * f (U y)) / c) x := by
  have ht : HasDerivAt (fun z : ℝ => (x - z) / c) (-1 / c) x := by
    simpa using ((hasDerivAt_const x x).sub (hasDerivAt_id x)).div_const c
  have hzero : (x - x) / c = 0 := by simp
  have h := (hU.2.2.2 x ((x - x) / c)).comp x ht
  rw [hzero] at h
  have hEq : (fun z : ℝ => U (x - c * ((x - z) / c))) = U := by
    funext z
    congr 1
    field_simp
    ring
  change HasDerivAt (fun z : ℝ => U (x - c * ((x - z) / c))) _ x at h
  rw [hEq] at h
  convert h using 1
  simp only [mul_zero, sub_zero]
  ring

private theorem profile_eq_convolution_of_zero {w f U : ℝ → ℝ} {a b : ℝ}
    (hU : IsTravellingFront w f a b 0 U) (x : ℝ) :
    U x = ∫ y, w (x - y) * f (U y) := by
  have h := (hU.2.2.2 x 0)
  simp only [zero_mul, sub_zero] at h
  linarith [h.unique (hasDerivAt_const (0 : ℝ) (U x))]

private noncomputable def convolution (w g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, w y * g (x - y)

private theorem convolution_eq (w g : ℝ → ℝ) (x : ℝ) :
    convolution w g x = ∫ y, w (x - y) * g y := by
  symm
  simpa [convolution] using
    integral_sub_left_eq_self (fun y => w y * g (x - y)) volume x

private theorem kernel_continuous {w : ℝ → ℝ} (hw : IsNeuralKernel w) : Continuous w := by
  obtain ⟨d, hd, hw⟩ := hw.absolutelyContinuous
  rw [funext hw]
  exact continuous_const.add (hd.continuous_primitive 0)

private theorem firing_strictMonoOn {f : ℝ → ℝ} {a m b : ℝ} (hf : IsBistable f a m b) :
    StrictMonoOn f (Set.Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hf.contDiff.continuous.continuousOn
    (fun x hx => hf.deriv_pos x (interior_subset hx))

private theorem firing_mem_Icc {f : ℝ → ℝ} {a m b : ℝ} (hf : IsBistable f a m b)
    {u : ℝ} (hu : u ∈ Set.Icc a b) : f u ∈ Set.Icc a b := by
  have hab := hf.lt₁₂.le.trans hf.lt₂₃.le
  have hmono := (firing_strictMonoOn hf).monotoneOn
  exact ⟨hf.fixed₁ ▸ hmono ⟨le_rfl, hab⟩ hu hu.1, hf.fixed₃ ▸ hmono hu ⟨hab, le_rfl⟩ hu.2⟩

private theorem norm_le_of_mem_Icc {x a b : ℝ} (hx : x ∈ Icc a b) :
    ‖x‖ ≤ max |a| |b| := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hx.1, le_max_left |a| |b|, neg_abs_le a],
    hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

private theorem firing_norm_le {f : ℝ → ℝ} {a m b : ℝ} (hf : IsBistable f a m b)
    {u : ℝ} (hu : u ∈ Set.Icc a b) : ‖f u‖ ≤ max |a| |b| :=
  norm_le_of_mem_Icc (firing_mem_Icc hf hu)

private theorem convolution_integrable {w g : ℝ → ℝ} (hw : Integrable w)
    (hg : Measurable g) {M : ℝ} (hb : ∀ x, ‖g x‖ ≤ M) (x : ℝ) :
    Integrable (fun y => w y * g (x - y)) := by
  exact hw.mul_bdd (hg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => hb (x - y))

private theorem convolution_mem_Icc {w g : ℝ → ℝ} (hw : IsNeuralKernel w) (hg : Measurable g)
    {a b : ℝ} (hb : ∀ x, g x ∈ Icc a b) (x : ℝ) :
    convolution w g x ∈ Icc a b := by
  have hi := convolution_integrable hw.integrable hg (fun y => norm_le_of_mem_Icc (hb y)) x
  have hwa (z : ℝ) : (∫ y, w y * z) = z := by rw [integral_mul_const, hw.integral_eq_one, one_mul]
  refine ⟨?_, ?_⟩
  · rw [← hwa a]
    exact integral_mono (hw.integrable.mul_const a) hi fun y =>
      mul_le_mul_of_nonneg_left (hb (x - y)).1 (hw.nonneg y)
  · rw [← hwa b]
    exact integral_mono hi (hw.integrable.mul_const b) fun y =>
      mul_le_mul_of_nonneg_left (hb (x - y)).2 (hw.nonneg y)

private theorem fixedPoint_convolution_bound {w : ℝ → ℝ} (hw : IsNeuralKernel w)
    {G : ℝ → ℝ} (hG : Measurable G) {r : ℝ} (hB : ∀ x, ‖G x‖ ≤ r)
    (x : ℝ) : ‖convolution w G x‖ ≤ r := by
  calc
    _ ≤ ∫ y, ‖w y * G (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, w y * r := by
      apply integral_mono (convolution_integrable hw.integrable hG hB x).norm
        (hw.integrable.mul_const _)
      intro y
      change ‖w y * G (x - y)‖ ≤ w y * r
      rw [norm_mul, Real.norm_of_nonneg (hw.nonneg y)]
      exact mul_le_mul_of_nonneg_left (hB _) (hw.nonneg y)
    _ = _ := by rw [integral_mul_const, hw.integral_eq_one, one_mul]

private theorem convolution_continuous {w g : ℝ → ℝ} (hw : Integrable w)
    (hg : Measurable g) {M : ℝ} (hb : ∀ x, ‖g x‖ ≤ M) :
    Continuous (fun x => ∫ y, w (x - y) * g y) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := measurePreserving_funUnique volume (Fin 1)
  have hw' : Integrable (w ∘ e) := (he.integrable_comp hw.aestronglyMeasurable).2 hw
  have hconv :=
    open MathlibExt.MeasureTheory.ConvolutionIntegrableBoundedUniformWanted in
    uniformContinuous_convolution_integrable_bounded 1 (w ∘ e) (g ∘ e) hw' (hg.comp he.measurable)
      (isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨x, rfl⟩; exact hb (e x)⟩)
  have h := hconv.continuous.comp (continuous_pi fun _ => continuous_id :
    Continuous (fun x : ℝ => fun _ : Fin 1 => x))
  convert h using 1
  funext x
  exact (he.integral_comp e.measurableEmbedding (fun y => w (x - y) * g y)).symm

private theorem profile_continuous {w f U : ℝ → ℝ} {a m b c : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (hU : IsTravellingFront w f a b c U) : Continuous U := by
  by_cases hc : c = 0
  · subst c
    have hUeq : U = fun x => ∫ y, w (x - y) * f (U y) :=
      funext (profile_eq_convolution_of_zero hU)
    nth_rw 1 [hUeq]
    exact convolution_continuous hw.integrable
      (hf.contDiff.continuous.measurable.comp hU.1.measurable)
      (fun x => firing_norm_le hf (profile_mem_Icc hU x))
  · exact continuous_iff_continuousAt.mpr fun x => (profile_hasDerivAt hU hc x).continuousAt

private theorem profile_equation {w f U : ℝ → ℝ} {a b c : ℝ}
    (hU : IsTravellingFront w f a b c U) (x : ℝ) :
    U x - c * deriv U x = convolution w (f ∘ U) x := by
  rw [convolution_eq]
  simp only [Function.comp_apply]
  by_cases hc : c = 0
  · subst c
    simpa using profile_eq_convolution_of_zero hU x
  · rw [(profile_hasDerivAt hU hc x).deriv]
    field_simp
    ring

private theorem convolution_firing_integrable {w f U : ℝ → ℝ} {a m b : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (hU : Measurable U) (hUb : ∀ x, U x ∈ Icc a b) (x : ℝ) :
    Integrable (fun y => w y * f (U (x - y))) :=
  convolution_integrable hw.integrable (hf.contDiff.continuous.measurable.comp hU)
    (fun y => firing_norm_le hf (hUb y)) x

private theorem gap_le_convolution_at_max {w f U V : ℝ → ℝ} {c d x : ℝ}
    (hV : Antitone V) (hcd : c ≤ d)
    (hUt : HasDerivAt (fun t => U (x - c * t)) (-U x + convolution w (f ∘ U) x) 0)
    (hVt : HasDerivAt (fun t => V (x - d * t)) (-V x + convolution w (f ∘ V) x) 0)
    (hmax : ∀ y, V y - U y ≤ V x - U x) :
    V x - U x ≤ convolution w (f ∘ V) x - convolution w (f ∘ U) x := by
  have h := (hVt.sub hUt).tendsto_slope_zero_left
  have hn := ge_of_tendsto h (b := 0) ?_
  · linarith
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≤ 0 := le_of_lt (mem_Iio.mp ht)
    have hle : x - c * t ≤ x - d * t := by
      nlinarith [mul_le_mul_of_nonpos_right hcd ht']
    simp only [zero_add, Pi.sub_apply, mul_zero, sub_zero, smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht') <|
      sub_nonpos.mpr ((sub_le_sub_right (hV hle) _).trans (hmax (x - c * t)))

private theorem front_deriv_time_at_zero {w f U : ℝ → ℝ} {a b c : ℝ}
    (hU : IsTravellingFront w f a b c U) (x : ℝ) :
    HasDerivAt (fun t => U (x - c * t)) (-U x + convolution w (f ∘ U) x) 0 := by
  simpa [convolution_eq, Function.comp_apply] using hU.2.2.2 x 0

private theorem convolution_gap_eq_integral {w f U V : ℝ → ℝ} {a m b : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (hU : Continuous U) (hV : Continuous V) (hUb : ∀ x, U x ∈ Icc a b)
    (hVb : ∀ x, V x ∈ Icc a b) (x : ℝ) :
    convolution w (f ∘ V) x - convolution w (f ∘ U) x =
      ∫ y, w y * (f (V (x - y)) - f (U (x - y))) := by
  simp only [convolution, Function.comp_apply]
  rw [← integral_sub
    (convolution_firing_integrable hw hf hV.measurable hVb x)
    (convolution_firing_integrable hw hf hU.measurable hUb x)]
  simp only [mul_sub]

private theorem kernel_positive_somewhere {w : ℝ → ℝ} (hw : IsNeuralKernel w) :
    ∃ s, 0 < w s := by
  by_contra! h
  have hn : w = 0 := funext fun y => le_antisymm (h y) (hw.nonneg y)
  have h1 := hw.integral_eq_one
  simp [hn] at h1

-- Two successive steps through points where the even kernel is positive reach a
-- neighborhood of the starting point, so every nonempty closed invariant set is open.
private theorem kernel_eq_univ {w : ℝ → ℝ} (hw : IsNeuralKernel w) {S : Set ℝ}
    (hSc : IsClosed S) (hne : S.Nonempty)
    (hstep : ∀ x ∈ S, ∀ y, 0 < w y → x - y ∈ S) : S = univ := by
  obtain ⟨s, hs⟩ := kernel_positive_somewhere hw
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hxs : x + s ∈ S := by
      simpa only [sub_neg_eq_add] using hstep x hx (-s) ((hw.even s).symm ▸ hs)
    have ho : IsOpen {z : ℝ | 0 < w (x + s - z)} :=
      isOpen_lt continuous_const ((kernel_continuous hw).comp
        (continuous_const.sub continuous_id))
    have hxo : x ∈ {z : ℝ | 0 < w (x + s - z)} := by
      simpa only [mem_ofPred_eq, add_sub_cancel_left] using hs
    filter_upwards [ho.mem_nhds hxo] with z hz
    simpa only [sub_sub_cancel] using hstep (x + s) hxs (x + s - z) hz
  have hcl : IsClopen S := ⟨hSc, hSo⟩
  exact hcl.eq_univ hne

private theorem eq_of_ordered_contact {w f U V : ℝ → ℝ} {a m b : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (hU : Continuous U) (hV : Continuous V) (hUb : ∀ x, U x ∈ Icc a b)
    (hVb : ∀ x, V x ∈ Icc a b) (hle : ∀ x, V x ≤ U x)
    (hgap : ∀ x, V x = U x → 0 ≤ convolution w (f ∘ V) x - convolution w (f ∘ U) x)
    {x₀ : ℝ} (hx₀ : V x₀ = U x₀) : V = U := by
  have hwc := kernel_continuous hw
  have hprop (x : ℝ) (hx : V x = U x) (y : ℝ) (hy : 0 < w y) : V (x - y) = U (x - y) := by
    let g (t : ℝ) := w t * (f (U (x - t)) - f (V (x - t)))
    have hgi : Integrable g := by
      simp only [g, mul_sub]
      exact
        (convolution_firing_integrable hw hf hU.measurable hUb x).sub
          (convolution_firing_integrable hw hf hV.measurable hVb x)
    have hgn (t : ℝ) : 0 ≤ g t :=
      mul_nonneg (hw.nonneg t) (sub_nonneg.mpr ((firing_strictMonoOn hf).monotoneOn
        (hVb (x - t)) (hUb (x - t)) (hle (x - t))))
    have hgc : Continuous g := by
      have hfc := hf.contDiff.continuous
      unfold g
      fun_prop
    have hz : ∫ t, g t = 0 := by
      refine le_antisymm ?_ (integral_nonneg hgn)
      have heq : g = (fun t => -(w t * (f (V (x - t)) - f (U (x - t))))) := by
        funext t
        simp only [g]
        ring
      rw [heq, integral_neg, ← convolution_gap_eq_integral hw hf hU hV hUb hVb x]
      exact neg_nonpos.mpr (hgap x hx)
    have hgae := (integral_eq_zero_iff_of_nonneg hgn hgi).mp hz
    have he := congrFun (Measure.eq_of_ae_eq hgae hgc continuous_zero) y
    have he' : f (U (x - y)) = f (V (x - y)) :=
      sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hy.ne')
    exact ((firing_strictMonoOn hf).injOn (hUb _) (hVb _) he').symm
  let S : Set ℝ := {x | V x = U x}
  have hS : S = univ := kernel_eq_univ hw (isClosed_eq hV hU) ⟨x₀, hx₀⟩ hprop
  exact funext fun x => by
    have : x ∈ S := hS.symm ▸ mem_univ x
    exact this

private theorem profile_between_limits {w f U : ℝ → ℝ} {l m r a b c : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f l m r)
    (hU : IsTravellingFront w f a b c U) (hUc : Continuous U)
    (hsub : Icc a b ⊆ Icc l r) (ha : f a = a) (hb : f b = b)
    (hab : a < b) (x : ℝ) : U x ∈ Ioo a b := by
  have hUb := profile_mem_Icc hU
  have hconst (u y : ℝ) (hu : f u = u) :
      convolution w (fun _ => f u) y = u := by
    simp [convolution, integral_mul_const, hw.integral_eq_one, hu]
  have hc (u d y : ℝ) (hu : f u = u) :
      HasDerivAt (fun t : ℝ => (fun _ : ℝ => u) (y - d * t))
        (-u + convolution w (f ∘ fun _ : ℝ => u) y) 0 := by
    simpa [Function.comp_def, hconst u y hu] using hasDerivAt_const (0 : ℝ) u
  constructor
  · refine (hUb x).1.lt_of_ne fun h => ?_
    have he : (fun _ : ℝ => a) = U :=
      eq_of_ordered_contact hw hf hUc continuous_const (fun y => hsub (hUb y))
        (fun _ => hsub ⟨le_rfl, hab.le⟩) (fun y => (hUb y).1)
        (fun y hy => by
          have hmax := gap_le_convolution_at_max (U := U) (V := fun _ => a)
            (c := c) (d := c) (x := y) (fun _ _ _ => le_rfl) le_rfl
            (front_deriv_time_at_zero hU y) (hc a c y ha)
            (fun z => by linarith [(hUb z).1])
          change a = U y at hy
          linarith) h
    have hlim := hU.2.1
    rw [← he] at hlim
    exact hab.ne (tendsto_nhds_unique tendsto_const_nhds hlim)
  · refine (hUb x).2.lt_of_ne fun h => ?_
    have he : U = (fun _ : ℝ => b) :=
      eq_of_ordered_contact hw hf continuous_const hUc
        (fun _ => hsub ⟨hab.le, le_rfl⟩) (fun y => hsub (hUb y)) (fun y => (hUb y).2)
        (fun y hy => by
          have hmax := gap_le_convolution_at_max (U := fun _ => b) (V := U)
            (c := c) (d := c) (x := y) hU.1 le_rfl
            (hc b c y hb) (front_deriv_time_at_zero hU y)
            (fun z => by linarith [(hUb z).2])
          change U y = b at hy
          linarith) h
    have hlim := hU.2.2.1
    rw [he] at hlim
    exact hab.ne (tendsto_nhds_unique hlim tendsto_const_nhds)

private theorem profile_mem_Ioo {w f U : ℝ → ℝ} {a m b c : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (hU : IsTravellingFront w f a b c U) (x : ℝ) : U x ∈ Ioo a b :=
  profile_between_limits hw hf hU (profile_continuous hw hf hU) (Subset.refl _)
    hf.fixed₁ hf.fixed₃ (hf.lt₁₂.trans hf.lt₂₃) x

private theorem profile_shift {w f U : ℝ → ℝ} {a b c : ℝ}
    (hU : IsTravellingFront w f a b c U) (s : ℝ) :
    IsTravellingFront w f a b c (fun x => U (x + s)) := by
  refine ⟨fun x y hxy => hU.1 (add_le_add_left hxy s),
    hU.2.1.comp (tendsto_atBot_add_const_right _ _ tendsto_id),
    hU.2.2.1.comp (tendsto_atTop_add_const_right _ _ tendsto_id), ?_⟩
  intro x t
  have h := hU.2.2.2 (x + s) t
  have hfun : (fun r => U (x - c * r + s)) = (fun r => U (x + s - c * r)) := by
    funext r
    congr 1
    ring
  have hint : (∫ y, w (x - y) * f (U (y - c * t + s))) =
      ∫ y, w (x + s - y) * f (U (y - c * t)) := by
    convert integral_add_left_eq_self
      (μ := volume) (fun y => w (x + s - y) * f (U (y - c * t))) s using 1
    congr 1 with y
    rw [show x + s - (s + y) = x - y by ring, show s + y - c * t = y - c * t + s by ring]
  have harg : x - c * t + s = x + s - c * t := by ring
  simpa only [hfun, hint, harg] using h

private theorem firing_contracts_near {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u : ℝ} (hu : deriv f u < 1) :
    ∃ e > 0, ∀ r ∈ Ioo (u - e) (u + e), ∀ s ∈ Ioo (u - e) (u + e),
      r < s → f s - f r < s - r := by
  have hd := hf.differentiable (by norm_num)
  have hc : Continuous (deriv f) := hf.continuous_deriv_one
  have hnh : ∀ᶠ v in 𝓝 u, deriv f v < 1 := hc.continuousAt (gt_mem_nhds hu)
  obtain ⟨e, he, he'⟩ := Metric.mem_nhds_iff.mp hnh
  have hmono : StrictMonoOn (fun v => v - f v) (Ioo (u - e) (u + e)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (continuous_id.sub hf.continuous).continuousOn ?_
    intro v hv
    have hder := ((hasDerivAt_id v).sub ((hd v).hasDerivAt)).deriv
    change deriv (fun z => z - f z) v = 1 - deriv f v at hder
    have hball : v ∈ Metric.ball u e := by
      have hi := interior_subset hv
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    rw [hder]
    exact sub_pos.mpr (he' hball)
  exact ⟨e, he, fun r hr s hs hrs => by linarith [hmono hr hs hrs]⟩

private theorem ordered_of_ordered_between_tails {w f U V : ℝ → ℝ} {a m b c d : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b) (hcd : c ≤ d)
    (hU : IsTravellingFront w f a b c U) (hV : IsTravellingFront w f a b d V)
    (hcontract : ∀ x, U x < V x → f (V x) - f (U x) < V x - U x) :
    ∀ x, V x ≤ U x := by
  intro z
  by_contra! hz
  have hUc := profile_continuous hw hf hU
  have hVc := profile_continuous hw hf hV
  have hpos : 0 < V z - U z := sub_pos.mpr hz
  have hbot : Tendsto (fun y => V y - U y) atBot (𝓝 0) := by
    simpa using hV.2.1.sub hU.2.1
  have htop : Tendsto (fun y => V y - U y) atTop (𝓝 0) := by
    simpa using hV.2.2.1.sub hU.2.2.1
  have htail : ∀ᶠ y in cocompact ℝ, V y - U y ≤ V z - U z := by
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    exact ⟨hbot.eventually (Iic_mem_nhds hpos), htop.eventually (Iic_mem_nhds hpos)⟩
  obtain ⟨x, hx⟩ := (hVc.sub hUc).exists_forall_ge' z htail
  have hm : 0 < V x - U x := hpos.trans_le (hx z)
  have hg := gap_le_convolution_at_max hV.1 hcd
    (front_deriv_time_at_zero hU x) (front_deriv_time_at_zero hV x) hx
  rw [convolution_gap_eq_integral hw hf hUc hVc (profile_mem_Icc hU) (profile_mem_Icc hV)] at hg
  let g (y : ℝ) := w y * (f (V (x - y)) - f (U (x - y)))
  let k (y : ℝ) := w y * (V x - U x)
  have hlt (y : ℝ) : f (V y) - f (U y) < V x - U x := by
    by_cases hy : U y < V y
    · exact (hcontract y hy).trans_le (hx y)
    · exact (sub_nonpos.mpr ((firing_strictMonoOn hf).monotoneOn
        (profile_mem_Icc hV y) (profile_mem_Icc hU y) (le_of_not_gt hy))).trans_lt hm
  have hle : g ≤ k := fun y => mul_le_mul_of_nonneg_left (hlt (x - y)).le (hw.nonneg y)
  have hgi : Integrable g := by
    convert (convolution_firing_integrable hw hf hVc.measurable (profile_mem_Icc hV) x).sub
      (convolution_firing_integrable hw hf hUc.measurable (profile_mem_Icc hU) x) using 1
    funext y
    simp only [g, Pi.sub_apply, mul_sub]
  have hki : Integrable k := hw.integrable.mul_const _
  have hik : (∫ y, k y) = V x - U x := by
    simp [k, integral_mul_const, hw.integral_eq_one]
  have he : (∫ y, g y) = ∫ y, k y :=
    le_antisymm (integral_mono hgi hki hle) (hik.symm ▸ hg)
  have hgc : Continuous g := by
    have hwc := kernel_continuous hw
    have hfc := hf.contDiff.continuous
    unfold g
    fun_prop
  have hkc : Continuous k := (kernel_continuous hw).mul continuous_const
  have heq := Measure.eq_of_ae_eq
    ((integral_eq_iff_of_ae_le hgi hki (Eventually.of_forall hle)).mp he) hgc hkc
  obtain ⟨s, hs⟩ := kernel_positive_somewhere hw
  exact (mul_lt_mul_of_pos_left (hlt (x - s)) hs).ne (congrFun heq s)

private theorem ordered_shift_eq {w f U V : ℝ → ℝ} {a m b c d : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b) (hcd : c ≤ d)
    (hU : IsTravellingFront w f a b c U) (hV : IsTravellingFront w f a b d V) :
    ∃ s, ∀ x, V x = U (x + s) := by
  have hUc := profile_continuous hw hf hU
  have hVc := profile_continuous hw hf hV
  obtain ⟨ea, hea, ha⟩ := firing_contracts_near hf.contDiff hf.stable₁
  obtain ⟨eb, heb, hb⟩ := firing_contracts_near hf.contDiff hf.stable₃
  have compare (s L R : ℝ) (hL : b - eb < U (L + s)) (hR : V R < a + ea)
      (hcenter : ∀ x ∈ Icc L R, V x ≤ U (x + s)) :
      ∀ x, V x ≤ U (x + s) := by
    apply ordered_of_ordered_between_tails hw hf hcd (profile_shift hU s) hV
    intro x hx
    change U (x + s) < V x at hx
    have hUmem := profile_mem_Icc hU (x + s)
    have hVmem := profile_mem_Icc hV x
    by_cases hxL : x ≤ L
    · have hlow := hL.trans_le (hU.1 (add_le_add_left hxL s))
      have hhigh : V x < b + eb := by linarith [hVmem.2]
      exact hb _ ⟨hlow, hx.trans hhigh⟩ _ ⟨hlow.trans hx, hhigh⟩ hx
    by_cases hxR : R ≤ x
    · have hhigh := (hV.1 hxR).trans_lt hR
      have hlow : a - ea < U (x + s) := by linarith [hUmem.1]
      exact ha _ ⟨hlow, hx.trans hhigh⟩ _ ⟨hlow.trans hx, hhigh⟩ hx
    exact (not_lt_of_ge (hcenter x ⟨le_of_not_ge hxL, le_of_not_ge hxR⟩) hx).elim
  let S : Set ℝ := {s | ∀ x, V x ≤ U (x + s)}
  have hSc : IsClosed S := by
    have heq : S = ⋂ x : ℝ, {s | V x ≤ U (x + s)} := by
      ext s
      simp [S]
    rw [heq]
    exact isClosed_iInter fun x =>
      isClosed_le continuous_const (hUc.comp (continuous_const.add continuous_id))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hV.2.2.1.eventually
    (gt_mem_nhds (lt_add_of_pos_right a hea)))
  have hSne : S.Nonempty := by
    let L := R - 1
    have hLlt := (profile_mem_Ioo hw hf hV L).2
    have hmax : max (b - eb) (V L) < b := max_lt_iff.mpr ⟨by linarith, hLlt⟩
    obtain ⟨t, ht⟩ := eventually_atBot.mp (hU.2.1.eventually (lt_mem_nhds hmax))
    let s := t - R
    have hRS : max (b - eb) (V L) < U (R + s) := ht _ (by dsimp [s]; linarith)
    refine ⟨s, compare s L R ?_ (hR R le_rfl) ?_⟩
    · exact ((le_max_left _ _).trans_lt hRS).trans_le
        (hU.1 (add_le_add (sub_le_self R zero_le_one : L ≤ R) (le_refl s)))
    · intro x hx
      exact (hV.1 hx.1).trans ((le_max_right _ _).trans
        (hRS.le.trans (hU.1 (add_le_add hx.2 (le_refl s)))))
  have hSbdd : BddAbove S := by
    obtain ⟨t, ht⟩ := eventually_atTop.mp (hU.2.2.1.eventually
      (gt_mem_nhds (profile_mem_Ioo hw hf hV 0).1))
    refine ⟨t, fun s hs => le_of_not_ge fun hst => ?_⟩
    have hs' : V 0 ≤ U s := by simpa using hs 0
    exact (not_lt_of_ge hs') (ht s hst)
  let s := sSup S
  have hs : ∀ x, V x ≤ U (x + s) := hSc.csSup_mem hSne hSbdd
  have hcontact : ∃ x, V x = U (x + s) := by
    by_contra! hn
    obtain ⟨t, ht⟩ := eventually_atBot.mp (hU.2.1.eventually
      (lt_mem_nhds (sub_lt_self b heb)))
    let L := min R (t - s - 1)
    have hLR : L ≤ R := min_le_left _ _
    have hLt : L + s + 1 ≤ t := by linarith [min_le_right R (t - s - 1)]
    obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hLR)
      ((hUc.comp (continuous_id.add continuous_const)).sub hVc).continuousOn
    have hpos : 0 < U (z + s) - V z := sub_pos.mpr ((hs z).lt_of_ne (hn z))
    obtain ⟨δ, hδ, huni⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (s := Icc (L + s) (R + s + 1)) hUc.continuousOn) _ hpos
    let e := min (δ / 2) 1
    have he : 0 < e := lt_min (by linarith) zero_lt_one
    have he1 : e ≤ 1 := min_le_right _ _
    have heδ : e < δ := (min_le_left _ _).trans_lt (by linarith)
    have hnew : s + e ∈ S := by
      refine compare (s + e) L R (ht _ (by linarith)) (hR R le_rfl) ?_
      intro x hx
      have hx₁ : x + s ∈ Icc (L + s) (R + s + 1) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx₂ : x + (s + e) ∈ Icc (L + s) (R + s + 1) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hdist : dist (x + s) (x + (s + e)) < δ := by
        rw [Real.dist_eq]
        convert heδ using 1
        have heq : x + s - (x + (s + e)) = -e := by ring
        rw [heq, abs_neg, abs_of_pos he]
      have hh := huni (x + s) hx₁ (x + (s + e)) hx₂ hdist
      rw [Real.dist_eq, abs_lt] at hh
      have hmin : U (z + s) - V z ≤ U (x + s) - V x := hz hx
      linarith [hh.2]
    exact (not_le_of_gt (lt_add_of_pos_right s he)) (le_csSup hSbdd hnew)
  obtain ⟨z, hz⟩ := hcontact
  have hUs := profile_shift hU s
  have hgap x (hx : V x = U (x + s)) :
      0 ≤ convolution w (f ∘ V) x - convolution w (f ∘ fun y => U (y + s)) x := by
    have h := gap_le_convolution_at_max (U := fun y => U (y + s)) hV.1 hcd
      (front_deriv_time_at_zero hUs x) (front_deriv_time_at_zero hV x)
      (by intro y; linarith [hs y])
    simpa only [hx, sub_self] using h
  have he := eq_of_ordered_contact hw hf (profile_continuous hw hf hUs) hVc
    (profile_mem_Icc hUs) (profile_mem_Icc hV) hs hgap hz
  exact ⟨s, congrFun he⟩

private theorem convolution_hasDerivAt {w : ℝ → ℝ} (hw : IsNeuralKernel w) {M : ℝ}
    (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : ℝ → ℝ}, Measurable g → (∀ x, ‖g x‖ ≤ M) →
      ∃ d : ℝ → ℝ, Continuous d ∧ (∀ x, HasDerivAt (convolution w g) (d x) x) ∧
        ∀ x, ‖d x‖ ≤ C := by
  obtain ⟨q, hq, hw₀⟩ := hw.absolutelyContinuous
  let v := hq.aemeasurable.mk q
  have hv : Measurable v := hq.aemeasurable.measurable_mk
  have hqv : q =ᵐ[volume] v := hq.aemeasurable.ae_eq_mk
  have hvi : Integrable v := hq.congr hqv
  have hwv (x : ℝ) : w x = w 0 + ∫ y in (0 : ℝ)..x, v y := by
    rw [hw₀ x, intervalIntegral.integral_congr_ae]
    filter_upwards [hqv] with y hy using fun _ => hy
  let C := M * ∫ y, ‖v y‖
  refine ⟨C, mul_nonneg hM (integral_nonneg fun _ => norm_nonneg _), ?_⟩
  intro g hg hgb
  let D := fun x : ℝ => ∫ y, v (x - y) * g y
  have hDc : Continuous D := convolution_continuous hvi hg hgb
  have hvtrans (x : ℝ) : Integrable (fun y => v (x - y)) :=
    (integrable_comp_sub_left v x).mpr hvi
  have hslice (x : ℝ) : Integrable (fun y => v (x - y) * g y) :=
    (hvtrans x).mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hgb)
  have hbound (x : ℝ) : (∫ y, ‖v (x - y) * g y‖) ≤ C := by
    calc
      _ ≤ ∫ y, M * ‖v (x - y)‖ := by
        apply integral_mono (hslice x).norm ((hvtrans x).norm.const_mul M)
        intro y
        change ‖v (x - y) * g y‖ ≤ M * ‖v (x - y)‖
        rw [norm_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hgb y) (norm_nonneg _)
      _ = C := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun y => ‖v y‖) volume]
  have hint (x : ℝ) :
      Integrable (fun p : ℝ × ℝ => v (p.1 - p.2) * g p.2)
        ((volume.restrict (uIoc 0 x)).prod volume) := by
    have hm : Measurable (fun p : ℝ × ℝ => v (p.1 - p.2) * g p.2) :=
      (hv.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hslice, ?_⟩
    have hfinite : IsFiniteMeasure (volume.restrict (uIoc 0 x)) :=
      ⟨measure_lt_top (volume.restrict (Icc (min 0 x) (max 0 x))) univ |>.trans_le'
        (by gcongr; exact uIoc_subset_uIcc)⟩
    apply (integrable_const C).mono'
    · exact hm.norm.aestronglyMeasurable.integral_prod_right'
    · exact Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hbound z
  have hwtrans (x : ℝ) : Integrable (fun y => w (x - y) * g y) := by
    exact ((integrable_comp_sub_left w x).mpr hw.integrable).mul_bdd
      hg.aestronglyMeasurable (Eventually.of_forall hgb)
  have hprimitive (x : ℝ) :
      convolution w g x = convolution w g 0 + ∫ z in (0 : ℝ)..x, D z := by
    rw [convolution_eq w g x, convolution_eq w g 0, ← sub_eq_iff_eq_add']
    rw [← integral_sub (hwtrans x) (hwtrans 0)]
    unfold D
    rw [intervalIntegral_integral_swap (hint x)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [← sub_mul, intervalIntegral.integral_mul_const]
    congr 1
    rw [intervalIntegral.integral_comp_sub_right]
    rw [hwv (x - y), hwv (0 - y)]
    have hi (s t : ℝ) : IntervalIntegrable v volume s t := hvi.intervalIntegrable
    linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 (0 - y))
      (hi (0 - y) (x - y))]
  refine ⟨D, hDc, fun x => ?_, fun x => (norm_integral_le_integral_norm _).trans (hbound x)⟩
  rw [funext hprimitive]
  exact (hDc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _

/-- Two fronts of the same bistable neural field have equal speeds and translated profiles. -/
private theorem travellingFront_unique {w f U V : ℝ → ℝ} {a m b c d : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (hU : IsTravellingFront w f a b c U) (hV : IsTravellingFront w f a b d V) :
    d = c ∧ ∃ s, ∀ x, V x = U (x + s) := by
  wlog hcd : c ≤ d generalizing U V c d
  · obtain ⟨h, s, hs⟩ := this hV hU (le_of_not_ge hcd)
    refine ⟨h.symm, -s, fun x => ?_⟩
    simpa only [add_assoc, neg_add_cancel, add_zero] using (hs (x + -s)).symm
  obtain ⟨s, hs⟩ := ordered_shift_eq hw hf hcd hU hV
  refine ⟨?_, s, hs⟩
  by_contra hne
  have he : V = fun x => U (x + s) := funext hs
  have hU' : IsTravellingFront w f a b c V := he.symm ▸ profile_shift hU s
  have hd (x : ℝ) : deriv V x = 0 := by
    have h₁ := profile_equation hU' x
    have h₂ := profile_equation hV x
    have hzero : (d - c) * deriv V x = 0 := by linarith only [h₁, h₂]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  have hdiff : Differentiable ℝ V := by
    intro x
    by_cases hc : c = 0
    · exact (profile_hasDerivAt hV (hc ▸ hne) x).differentiableAt
    · exact (profile_hasDerivAt hU' hc x).differentiableAt
  have hv : V = fun _ => V 0 := funext fun x => is_const_of_deriv_eq_zero hdiff hd x 0
  have ht := hV.2.2.1
  have hb := hV.2.1
  rw [hv] at ht hb
  exact (hf.lt₁₂.trans hf.lt₂₃).ne
    ((tendsto_nhds_unique tendsto_const_nhds ht).symm.trans
      (tendsto_nhds_unique tendsto_const_nhds hb))

private theorem profile_has_bounded_continuous_deriv {w f U : ℝ → ℝ} {a m b c : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (hU : IsTravellingFront w f a b c U) :
    ∃ d : ℝ → ℝ, Continuous d ∧ (∀ x, HasDerivAt U (d x) x) ∧
      ∃ C : ℝ, ∀ x, ‖d x‖ ≤ C := by
  have hg := hf.contDiff.continuous.measurable.comp hU.1.measurable
  have hgb x := firing_norm_le hf (profile_mem_Icc hU x)
  by_cases hc : c = 0
  · subst c
    have hEq : U = convolution w (f ∘ U) :=
      funext fun x => (profile_eq_convolution_of_zero hU x).trans (convolution_eq _ _ _).symm
    obtain ⟨C, _, hC⟩ := convolution_hasDerivAt hw ((abs_nonneg a).trans (le_max_left _ _))
    obtain ⟨d, hd, hder, hdb⟩ := hC hg hgb
    exact ⟨d, hd, fun x => hEq.symm ▸ hder x, C, hdb⟩
  have hW := convolution_continuous hw.integrable hg hgb
  let D := fun x => (U x - ∫ y, w (x - y) * f (U y)) / c
  refine ⟨D, ((profile_continuous hw hf hU).sub hW).div_const c,
    profile_hasDerivAt hU hc, (b - a) / |c|, fun x => ?_⟩
  have hmem := convolution_mem_Icc hw hg (fun y => firing_mem_Icc hf (profile_mem_Icc hU y)) x
  have hUx := profile_mem_Icc hU x
  change ‖(U x - (∫ y, w (x - y) * (f ∘ U) y)) / c‖ ≤ _
  rw [← convolution_eq w (f ∘ U) x, Real.norm_eq_abs, abs_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hUx.1, hmem.2],
    by linarith [hUx.2, hmem.1]⟩) (abs_nonneg c)

private theorem integrable_of_antitone_hasDerivAt {U D : ℝ → ℝ} {a b : ℝ}
    (hU : Antitone U) (hUb : ∀ x, U x ∈ Icc a b) (hD : Continuous D)
    (hd : ∀ x, HasDerivAt U (D x) x) :
    Integrable D := by
  have hn (x : ℝ) : D x ≤ 0 := (hd x).deriv ▸ hU.deriv_nonpos
  apply integrable_of_intervalIntegral_norm_bounded (b - a)
    (a := fun n : ℝ => -n) (b := fun n : ℝ => n)
    (fun n => hD.integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_neg_atTop_atBot tendsto_id
  apply Eventually.of_forall
  intro n
  simp_rw [Real.norm_eq_abs, abs_of_nonpos (hn _)]
  rw [intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hD.intervalIntegrable _ _)]
  linarith [(hUb n).1, (hUb (-n)).2]

-- Pair the shifts s and -s. Their contributions add to the integral of the derivative
-- of the product G(x - s) G(x), which depends only on the endpoint values.
private theorem integral_convolution_mul_deriv {w G D : ℝ → ℝ} {a b : ℝ}
    (hw : IsNeuralKernel w) (hGc : Continuous G) (hDc : Continuous D) (hDi : Integrable D)
    (hD : ∀ x, HasDerivAt G (D x) x)
    (hb : Tendsto G atBot (𝓝 b)) (ha : Tendsto G atTop (𝓝 a))
    {M : ℝ} (hGb : ∀ x, ‖G x‖ ≤ M) :
    (∫ x, convolution w G x * D x) = (a * a - b * b) / 2 := by
  let I (s : ℝ) := ∫ x, G (x - s) * D x
  have hGi (s : ℝ) : Integrable (fun x => G (x - s) * D x) :=
    hDi.bdd_mul (hGc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => hGb (x - s))
  have hsum (s : ℝ) : I s + I (-s) = a * a - b * b := by
    have hshift : I (-s) = ∫ x, G x * D (x - s) := by
      calc
        _ = ∫ x, G ((x - s) - -s) * D (x - s) := by
          symm
          simpa only [I, sub_eq_add_neg] using
            integral_add_right_eq_self (μ := volume) (fun x => G (x - -s) * D x) (-s)
        _ = _ := by simp
    rw [hshift]
    unfold I
    rw [← integral_add (hGi s) ?_]
    · have hmul (x : ℝ) :
          HasDerivAt (fun x => G (x - s) * G x)
            (G (x - s) * D x + G x * D (x - s)) x := by
        have hshiftder := (hD (x - s)).comp x ((hasDerivAt_id x).sub_const s)
        have hp := hshiftder.mul (hD x)
        change HasDerivAt (fun y => G (y - s) * G y) _ x at hp
        convert hp using 1
        simp only [Function.comp_apply, id_eq]
        ring
      have hint := (hGi s).add ((hDi.comp_sub_right s).bdd_mul
        hGc.aestronglyMeasurable (Eventually.of_forall hGb))
      refine integral_of_hasDerivAt_of_tendsto hmul ?_
        ((hb.comp (tendsto_atBot_add_const_right _ (-s) tendsto_id)).mul hb)
        ((ha.comp (tendsto_atTop_add_const_right _ (-s) tendsto_id)).mul ha)
      exact hint
    · exact (hDi.comp_sub_right s).bdd_mul
        hGc.aestronglyMeasurable (Eventually.of_forall hGb)
  let F (x s : ℝ) := w s * G (x - s) * D x
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hbase := (hDi.norm.mul_prod hw.integrable.norm).const_mul M
    apply hbase.mono'
    · have hwc := kernel_continuous hw
      have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
      exact hc.aestronglyMeasurable
    · apply Eventually.of_forall
      intro p
      simp only [Function.uncurry, F, norm_mul]
      calc
        _ ≤ ‖w p.2‖ * M * ‖D p.1‖ := by gcongr; exact hGb _
        _ = _ := by ring
  have heq : (∫ x, convolution w G x * D x) = ∫ s, w s * I s := by
    calc
      _ = ∫ x, ∫ s, F x s := by simp only [convolution, F, integral_mul_const]
      _ = ∫ s, ∫ x, F x s := integral_integral_swap hF
      _ = _ := by
        simp_rw [F, mul_assoc, integral_const_mul]
        rfl
  have hi : Integrable (fun s => w s * I s) := by
    simpa only [Function.uncurry, F, mul_assoc, integral_const_mul, I] using
      hF.integral_prod_right
  have hin : Integrable (fun s => w s * I (-s)) := by
    simpa only [zero_sub, hw.even] using
      (integrable_comp_sub_left (fun s => w s * I s) 0).mpr hi
  have heven : (∫ s, w s * I (-s)) = ∫ s, w s * I s := by
    simpa only [hw.even] using integral_neg_eq_self (fun s => w s * I s) volume
  have havg : (∫ s, w s * I s) + (∫ s, w s * I s) = a * a - b * b := by
    nth_rw 2 [← heven]
    rw [← integral_add hi hin]
    simp only [← mul_add, hsum, integral_mul_const, hw.integral_eq_one, one_mul]
  rw [heq]
  linarith

private theorem integral_profile_reaction {f U D : ℝ → ℝ} {a m b : ℝ}
    (hf : IsBistable f a m b) (hU : ∀ x, HasDerivAt U (D x) x)
    (hUb : ∀ x, U x ∈ Icc a b)
    (ht : Tendsto U atTop (𝓝 a)) (hb : Tendsto U atBot (𝓝 b))
    {E : ℝ → ℝ} (hE : Integrable E) (heq : ∀ x, E x = deriv f (U x) * D x) :
    (∫ x, (U x - f (U x)) * E x) = ∫ u in a..b, (f u - u) := by
  let p := fun u : ℝ => u - f u
  have hpc : Continuous p := continuous_id.sub hf.contDiff.continuous
  let H := fun u : ℝ => (∫ t in a..u, p t) - p u ^ 2 / 2
  have hH (u : ℝ) : HasDerivAt H (p u * deriv f u) u := by
    have hp : HasDerivAt p (1 - deriv f u) u :=
      (hasDerivAt_id u).sub ((hf.contDiff.differentiable one_ne_zero u).hasDerivAt)
    convert (hpc.integral_hasStrictDerivAt a u).hasDerivAt.sub ((hp.pow 2).div_const 2)
      using 1
    ring
  have hHint : Integrable (fun x => p (U x) * E x) := by
    refine hE.bdd_mul (c := b - a) ((hpc.comp (continuous_iff_continuousAt.mpr
      fun x => (hU x).continuousAt)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x => ?_
    have hu := hUb x
    have hfu := firing_mem_Icc hf hu
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by dsimp [p]; linarith [hu.1, hfu.2], by dsimp [p]; linarith [hu.2, hfu.1]⟩
  have hHd (x : ℝ) : HasDerivAt (H ∘ U) (p (U x) * E x) x := by
    rw [heq, ← mul_assoc]
    exact (hH (U x)).comp x (hU x)
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun u => (hH u).continuousAt
  have h := integral_of_hasDerivAt_of_tendsto hHd hHint (hHc.continuousAt.tendsto.comp hb)
    (hHc.continuousAt.tendsto.comp ht)
  change (∫ x, p (U x) * E x) = ∫ u in a..b, (f u - u)
  rw [h]
  have hneg : -(∫ u in a..b, (u - f u)) = ∫ u in a..b, (f u - u) := by
    simp only [← intervalIntegral.integral_neg, neg_sub]
  simpa [H, p, hf.fixed₁, hf.fixed₃] using hneg

/-- The speed of an existing front has the sign of the integral of the firing rate minus the
identity between the two limiting states. -/
private theorem travellingFront_speed_sign {w f U : ℝ → ℝ} {a m b c : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (hU : IsTravellingFront w f a b c U) :
    (0 < c ↔ 0 < ∫ u in a..b, (f u - u)) ∧
      (c = 0 ↔ ∫ u in a..b, (f u - u) = 0) := by
  obtain ⟨D, hDc, hD, C, hDb⟩ := profile_has_bounded_continuous_deriv hw hf hU
  let G := f ∘ U
  let E := fun x : ℝ => deriv f (U x) * D x
  have hUc := profile_continuous hw hf hU
  have hGc : Continuous G := hf.contDiff.continuous.comp hUc
  have hEc : Continuous E := (hf.contDiff.continuous_deriv_one.comp hUc).mul hDc
  have hG (x : ℝ) : HasDerivAt G (E x) x :=
    ((hf.contDiff.differentiable one_ne_zero (U x)).hasDerivAt).comp x (hD x)
  have hGa : Tendsto G atTop (𝓝 a) :=
    hf.fixed₁ ▸ hf.contDiff.continuous.continuousAt.tendsto.comp hU.2.2.1
  have hGb : Tendsto G atBot (𝓝 b) :=
    hf.fixed₃ ▸ hf.contDiff.continuous.continuousAt.tendsto.comp hU.2.1
  have hGm x := firing_mem_Icc hf (profile_mem_Icc hU x)
  have hGn x := firing_norm_le hf (profile_mem_Icc hU x)
  have hEi : Integrable E := integrable_of_antitone_hasDerivAt
    (fun x y hxy => (firing_strictMonoOn hf).monotoneOn
      (profile_mem_Icc hU y) (profile_mem_Icc hU x) (hU.1 hxy)) hGm hEc hG
  have hGi : Integrable (fun x => G x * E x) :=
    hEi.bdd_mul hGc.aestronglyMeasurable (Eventually.of_forall hGn)
  have hI : (∫ x, G x * E x) = (a * a - b * b) / 2 := by
    have hP (x : ℝ) : HasDerivAt (fun x => G x * G x / 2) (G x * E x) x := by
      convert (((hG x).mul (hG x)).div_const 2) using 1
      ring
    have h := integral_of_hasDerivAt_of_tendsto hP hGi
      ((hGb.mul hGb).div_const 2) ((hGa.mul hGa).div_const 2)
    linarith
  have hA : (∫ x, (U x - G x) * E x) = ∫ u in a..b, (f u - u) :=
    integral_profile_reaction hf hD (profile_mem_Icc hU)
      hU.2.2.1 hU.2.1 hEi (fun _ => rfl)
  have hQ : Integrable (fun x => D x * E x) :=
    hEi.bdd_mul hDc.aestronglyMeasurable (Eventually.of_forall hDb)
  have hW : Integrable (fun x => convolution w G x * E x) := by
    have hcont : Continuous (convolution w G) := by
      have heq := funext (convolution_eq w G)
      rw [heq]
      exact convolution_continuous hw.integrable hGc.measurable hGn
    exact hEi.bdd_mul hcont.aestronglyMeasurable
      (Eventually.of_forall (fixedPoint_convolution_bound hw hGc.measurable hGn))
  have hInt :
      c * (∫ x, D x * E x) = ∫ u in a..b, (f u - u) := by
    calc
      _ = ∫ x, c * (D x * E x) := (integral_const_mul c _).symm
      _ = ∫ x, (U x - G x) * E x + (G x * E x - convolution w G x * E x) := by
        apply integral_congr_ae
        filter_upwards with x
        have he := profile_equation hU x
        rw [(hD x).deriv] at he
        linear_combination -E x * he
      _ = _ := by
        have hi : Integrable (fun x => (U x - G x) * E x) := by
          apply hEi.bdd_mul (c := b - a) (hUc.sub hGc).aestronglyMeasurable
          refine Eventually.of_forall fun x => ?_
          have hu := profile_mem_Icc hU x
          have hg := hGm x
          change ‖U x - f (U x)‖ ≤ b - a
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hu.1, hg.2], by linarith [hu.2, hg.1]⟩
        calc
          _ = (∫ x, (U x - G x) * E x) +
              ((∫ x, G x * E x) - ∫ x, convolution w G x * E x) := by
            simpa only [Pi.sub_apply] using
              (integral_add hi (hGi.sub hW)).trans (congrArg (_ + ·) (integral_sub hGi hW))
          _ = _ := by
            rw [hA, hI, integral_convolution_mul_deriv hw hGc hEc hEi hG hGb hGa hGn]
            ring
  have hn (x : ℝ) : 0 ≤ D x * E x := by
    have hp := (hf.deriv_pos _ (profile_mem_Icc hU x)).le
    dsimp [E]
    nlinarith only [mul_nonneg hp (sq_nonneg (D x))]
  have hpos : 0 < ∫ x, D x * E x := by
    refine (integral_nonneg hn).lt_of_ne fun hz => ?_
    have hae := (integral_eq_zero_iff_of_nonneg hn hQ).mp hz.symm
    have he := Measure.eq_of_ae_eq hae (hDc.mul hEc) continuous_zero
    have hd0 (x : ℝ) : deriv U x = 0 := by
      have hx : D x * E x = 0 := congrFun he x
      rw [(hD x).deriv]
      have hfp := hf.deriv_pos _ (profile_mem_Icc hU x)
      rcases mul_eq_zero.mp hx with hz | hz
      · exact hz
      · exact (mul_eq_zero.mp hz).resolve_left hfp.ne'
    have heq : U = fun _ => U 0 := funext fun x =>
      is_const_of_deriv_eq_zero (fun y => (hD y).differentiableAt) hd0 x 0
    have ht := hU.2.2.1
    have hb := hU.2.1
    rw [heq] at ht hb
    exact (hf.lt₁₂.trans hf.lt₂₃).ne
      ((tendsto_nhds_unique tendsto_const_nhds ht).symm.trans
        (tendsto_nhds_unique tendsto_const_nhds hb))
  simp only [← hInt, mul_pos_iff_of_pos_right hpos, mul_eq_zero,
    or_iff_left hpos.ne', iff_self, and_self]

private noncomputable def relax (c : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t) * g (x + c * t)

private theorem convolution_antitone {w g : ℝ → ℝ} (hw : IsNeuralKernel w) (hg : Antitone g)
    {a b : ℝ} (hb : ∀ x, g x ∈ Icc a b) : Antitone (convolution w g) := by
  intro x y hxy
  exact integral_mono
    (convolution_integrable hw.integrable hg.measurable (fun t => norm_le_of_mem_Icc (hb t)) y)
    (convolution_integrable hw.integrable hg.measurable (fun t => norm_le_of_mem_Icc (hb t)) x)
    (fun t => mul_le_mul_of_nonneg_left (hg (sub_le_sub_right hxy t)) (hw.nonneg t))

private theorem relax_integrable (c x : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ y, ‖g y‖ ≤ M) :
    IntegrableOn (fun t => Real.exp (-t) * g (x + c * t)) (Ioi 0) :=
  (integrableOn_exp_neg_Ioi 0).mul_bdd
    (hg.comp (by fun_prop : Measurable (fun t : ℝ => x + c * t))).aestronglyMeasurable
    (Eventually.of_forall fun _ => hb _)

private theorem relax_mem_Icc (c x : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    {a b : ℝ} (hb : ∀ x, g x ∈ Icc a b) : relax c g x ∈ Icc a b := by
  have hi := relax_integrable c x hg (fun y => norm_le_of_mem_Icc (hb y))
  have hz (z : ℝ) : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * z) = z := by
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  refine ⟨?_, ?_⟩
  · rw [← hz a]
    exact integral_mono ((integrableOn_exp_neg_Ioi 0).mul_const a) hi fun t =>
      mul_le_mul_of_nonneg_left (hb (x + c * t)).1 (Real.exp_pos _).le
  · rw [← hz b]
    exact integral_mono hi ((integrableOn_exp_neg_Ioi 0).mul_const b) fun t =>
      mul_le_mul_of_nonneg_left (hb (x + c * t)).2 (Real.exp_pos _).le

private theorem relax_antitone (c : ℝ) {g : ℝ → ℝ} (hg : Antitone g)
    {a b : ℝ} (hb : ∀ x, g x ∈ Icc a b) : Antitone (relax c g) := by
  intro x y hxy
  exact integral_mono
    (relax_integrable c y hg.measurable (fun t => norm_le_of_mem_Icc (hb t)))
    (relax_integrable c x hg.measurable (fun t => norm_le_of_mem_Icc (hb t)))
    (fun t => mul_le_mul_of_nonneg_left (hg (add_le_add hxy le_rfl)) (Real.exp_pos _).le)

private theorem relax_lipschitz (c : ℝ) {g : ℝ → ℝ} {C : NNReal} (hg : LipschitzWith C g)
    {M : ℝ} (hb : ∀ x, ‖g x‖ ≤ M) : LipschitzWith C (relax c g) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  let v := fun t : ℝ => Real.exp (-t)
  have hi z := relax_integrable c z hg.continuous.measurable hb
  rw [Real.dist_eq, ← Real.norm_eq_abs, relax, relax, ← integral_sub (hi x) (hi y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), v t * (C * dist x y) := by
      refine integral_mono ((hi x).sub (hi y)).norm
        ((integrableOn_exp_neg_Ioi 0).mul_const _) fun t => ?_
      change ‖v t * g (x + c * t) - v t * g (y + c * t)‖ ≤ _
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using
        hg.dist_le_mul (x + c * t) (y + c * t)
    _ = _ := by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

private theorem bounded_convolution_lipschitz {w : ℝ → ℝ} (hw : IsNeuralKernel w) {M : ℝ}
    (hM : 0 ≤ M) :
    ∃ L : NNReal, ∀ {g : ℝ → ℝ}, Measurable g → (∀ x, ‖g x‖ ≤ M) →
      LipschitzWith L (convolution w g) := by
  obtain ⟨C, hC, hn⟩ := convolution_hasDerivAt hw hM
  refine ⟨⟨C, hC⟩, ?_⟩
  intro g hg hb
  obtain ⟨d, _, hd, hdb⟩ := hn hg hb
  apply lipschitzWith_of_nnNorm_deriv_le (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv]
  exact hdb x

private theorem convolution_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {w : ℝ → ℝ} (hw : IsNeuralKernel w)
    {G : ι → ℝ → ℝ} {g : ℝ → ℝ} (hG : ∀ i, Measurable (G i)) {M : ℝ}
    (hB : ∀ i x, ‖G i x‖ ≤ M) (hlim : ∀ᵐ x, Tendsto (fun i => G i x) l (𝓝 (g x)))
    (x : ℝ) :
    Tendsto (fun i => convolution w (G i) x) l (𝓝 (convolution w g x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun t => w t * M)
  · exact Eventually.of_forall fun i => ((kernel_continuous hw).measurable.mul
      ((hG i).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun i => Eventually.of_forall fun t => by
      rw [norm_mul, Real.norm_of_nonneg (hw.nonneg t)]
      exact mul_le_mul_of_nonneg_left (hB i _) (hw.nonneg t)
  · exact hw.integrable.mul_const M
  · have ht := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.tendsto_ae
    filter_upwards [ht.eventually hlim] with t ht
    exact tendsto_const_nhds.mul ht

private theorem relax_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {c : ι → ℝ} {d : ℝ} (hc : Tendsto c l (𝓝 d))
    {G : ι → ℝ → ℝ} {g : ℝ → ℝ} {L : NNReal}
    (hL : ∀ i, LipschitzWith L (G i)) {M : ℝ} (hB : ∀ i x, ‖G i x‖ ≤ M)
    (hlim : ∀ x, Tendsto (fun i => G i x) l (𝓝 (g x))) (x : ℝ) :
    Tendsto (fun i => relax (c i) (G i) x) l (𝓝 (relax d g x)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun t : ℝ => Real.exp (-t) * M)
  · refine Eventually.of_forall fun i => Continuous.aestronglyMeasurable ?_
    have hg := (hL i).continuous
    fun_prop
  · exact Eventually.of_forall fun i => Eventually.of_forall fun t => by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hB i _) (Real.exp_pos _).le
  · exact (integrableOn_exp_neg_Ioi 0).mul_const M
  · apply Eventually.of_forall
    intro t
    apply tendsto_const_nhds.mul
    have hct : Tendsto (fun i => x + c i * t) l (𝓝 (x + d * t)) :=
      tendsto_const_nhds.add (hc.mul_const t)
    have hsmall : Tendsto (fun i => dist (G i (x + c i * t)) (G i (x + d * t))) l (𝓝 0) := by
      apply squeeze_zero (fun _ => dist_nonneg) (fun i => (hL i).dist_le_mul _ _)
      simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hct).const_mul (L : ℝ)
    have hu := tendsto_iff_dist_tendsto_zero.mp (hlim (x + d * t))
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => dist_triangle _ (G i (x + d * t)) _)
      (by simpa only [add_zero] using hsmall.add hu)

open scoped ContinuousMap

private def profileSet (a b : ℝ) (L : NNReal) : Set C(ℝ, ℝ) :=
  {U | (∀ x, U x ∈ Icc a b) ∧ Antitone U ∧ LipschitzWith L U}

private theorem profileSet_compact (a b : ℝ) (L : NNReal) :
    IsCompact (profileSet a b L) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · let S : Set (ℝ → ℝ) := {U | (∀ x, U x ∈ Icc a b) ∧ Antitone U ∧ LipschitzWith L U}
    have heq : ContinuousMap.toFun '' profileSet a b L = S := by
      ext U
      constructor
      · rintro ⟨V, hV, rfl⟩
        exact hV
      · intro hU
        exact ⟨⟨U, hU.2.2.continuous⟩, hU, rfl⟩
    rw [heq]
    have hc : IsCompact {U : ℝ → ℝ | ∀ x, U x ∈ Icc a b} :=
      isCompact_pi_infinite (fun _ => isCompact_Icc)
    refine hc.of_isClosed_subset ?_ (fun _ hU => hU.1)
    have hS :
        S = {U : ℝ → ℝ | ∀ x, U x ∈ Icc a b} ∩
          ((⋂ x : ℝ, ⋂ y : ℝ, ⋂ (_ : x ≤ y), {U | U y ≤ U x}) ∩
            ⋂ x : ℝ, ⋂ y : ℝ, {U | dist (U x) (U y) ≤ L * dist x y}) := by
      ext U
      simp [S, lipschitzWith_iff_dist_le_mul, Antitone]
    rw [hS]
    have hev (x : ℝ) : Continuous (fun U : ℝ → ℝ => U x) := continuous_apply x
    refine hc.isClosed.inter ?_
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_le (hev y) (hev x)
    · exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((hev x).dist (hev y)) continuous_const
  · exact (LipschitzWith.uniformEquicontinuous _ L
      (fun U : profileSet a b L => U.property.2.2)).equicontinuous

private theorem profileSet_convex (a b : ℝ) (L : NNReal) :
    Convex ℝ (profileSet a b L) := by
  intro U hU V hV p q hp hq hpq
  have hU' : ∀ x, U x ∈ Icc a b := hU.1
  have hV' : ∀ x, V x ∈ Icc a b := hV.1
  refine ⟨fun x => (convex_Icc a b) (hU' x) (hV' x) hp hq hpq, ?_, ?_⟩
  · intro x y hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hU.2.1 hxy) hp)
      (mul_le_mul_of_nonneg_left (hV.2.1 hxy) hq)
  · apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    change dist (p * U x + q * V x) (p * U y + q * V y) ≤ _
    simp only [Real.dist_eq]
    calc
      _ = |p * (U x - U y) + q * (V x - V y)| := by congr 1; ring
      _ ≤ p * |U x - U y| + q * |V x - V y| := by
        simpa only [abs_mul, abs_of_nonneg hp, abs_of_nonneg hq] using
          abs_add_le (p * (U x - U y)) (q * (V x - V y))
      _ ≤ _ := by
        have hu := hU.2.2.dist_le_mul x y
        have hv := hV.2.2.dist_le_mul x y
        simp only [Real.dist_eq] at hu hv
        nlinarith only [mul_le_mul_of_nonneg_left hu hp,
          mul_le_mul_of_nonneg_left hv hq, congrArg (fun z : ℝ => z * (L * |x - y|)) hpq]

private noncomputable def extendProfile (a b R : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < -R then b else if R < x then a else U x

private theorem extendProfile_properties {a b R : ℝ} {U : ℝ → ℝ} (hU : Antitone U)
    (hb : ∀ x, U x ∈ Icc a b) :
    (∀ x, extendProfile a b R U x ∈ Icc a b) ∧ Antitone (extendProfile a b R U) := by
  have hab := (hb 0).1.trans (hb 0).2
  refine ⟨fun x => ?_, fun x y hxy => ?_⟩
  · unfold extendProfile
    split
    · exact ⟨hab, le_rfl⟩
    · split
      · exact ⟨le_rfl, hab⟩
      · exact hb x
  · by_cases hx : x < -R
    · unfold extendProfile
      rw [ite_eq_left hx]
      split
      · exact le_rfl
      · split
        · exact hab
        · exact (hb y).2
    by_cases hy : R < y
    · have hy' : ¬ y < -R := fun h => hx (hxy.trans_lt h)
      rw [extendProfile, ite_eq_right hy', ite_eq_left hy, extendProfile, ite_eq_right hx]
      split
      · exact le_rfl
      · exact (hb x).1
    have hy' : ¬ y < -R := fun h => hx (hxy.trans_lt h)
    have hx' : ¬ R < x := fun h => hy (h.trans_le hxy)
    simpa only [extendProfile, ite_eq_right hx, ite_eq_right hy, ite_eq_right hy',
      ite_eq_right hx'] using hU hxy

private theorem convolution_tendsto_const {l : Filter ℝ} [l.IsCountablyGenerated]
    {w g : ℝ → ℝ} (hw : IsNeuralKernel w) (hg : Measurable g) {M q : ℝ}
    (hgb : ∀ x, ‖g x‖ ≤ M)
    (hlim : ∀ y, Tendsto (fun x => g (x - y)) l (𝓝 q)) :
    Tendsto (convolution w g) l (𝓝 q) := by
  have hh : (∫ y, w y * q) = q := by rw [integral_mul_const, hw.integral_eq_one, one_mul]
  rw [← hh]
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun t => w t * M)
  · exact Eventually.of_forall fun x => ((kernel_continuous hw).measurable.mul
      (hg.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun t => by
      rw [norm_mul, Real.norm_of_nonneg (hw.nonneg t)]
      exact mul_le_mul_of_nonneg_left (hgb _) (hw.nonneg t)
  · exact hw.integrable.mul_const M
  · exact Eventually.of_forall fun t => tendsto_const_nhds.mul (hlim t)

private theorem relax_tendsto_const {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {c : ι → ℝ} {g : ℝ → ℝ} (hg : Measurable g) {M q : ℝ}
    (hB : ∀ x, ‖g x‖ ≤ M)
    (x : ι → ℝ) (hl : ∀ t > 0, Tendsto (fun i => g (x i + c i * t)) l (𝓝 q)) :
    Tendsto (fun i => relax (c i) g (x i)) l (𝓝 q) := by
  have hh : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * q) = q := by
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  rw [← hh]
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun t : ℝ => Real.exp (-t) * M)
  · exact Eventually.of_forall fun i => ((Real.continuous_exp.comp continuous_neg).measurable.mul
      (hg.comp (by fun_prop : Measurable (fun t : ℝ => x i + c i * t)))).aestronglyMeasurable
  · exact Eventually.of_forall fun i => Eventually.of_forall fun t => by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hB _) (Real.exp_pos _).le
  · exact (integrableOn_exp_neg_Ioi 0).mul_const M
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tendsto_const_nhds.mul (hl t ht)

private theorem convolution_relax_le_of_le {a b : ℝ} {w G g : ℝ → ℝ} {c x : ℝ}
    (hw : IsNeuralKernel w) (hG : Measurable G) (hg : Measurable g)
    (hGB : ∀ y, G y ∈ Icc a b) (hgB : ∀ y, g y ∈ Icc a b)
    (hle : ∀ y, G y ≤ g y) :
    relax c (convolution w G) x ≤ relax c (convolution w g) x := by
  have hhn := fun y => norm_le_of_mem_Icc (hGB y)
  have hkn := fun y => norm_le_of_mem_Icc (hgB y)
  have hcont : ∀ {v : ℝ → ℝ}, Measurable v → (∀ y, ‖v y‖ ≤ max |a| |b|) →
      Continuous (convolution w v) := by
    intro v hv hvb
    rw [funext (convolution_eq w v)]
    exact convolution_continuous hw.integrable hv hvb
  apply integral_mono
    (relax_integrable c x (hcont hG hhn).measurable
      (fixedPoint_convolution_bound hw hG hhn))
    (relax_integrable c x (hcont hg hkn).measurable
      (fixedPoint_convolution_bound hw hg hkn))
  intro t
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact integral_mono (convolution_integrable hw.integrable hG hhn _)
    (convolution_integrable hw.integrable hg hkn _)
    (fun y => mul_le_mul_of_nonneg_left (hle _) (hw.nonneg y))

private theorem firing_above_id {f : ℝ → ℝ} {a m b : ℝ} (hf : IsBistable f a m b)
    {u : ℝ} (hu : u ∈ Ioo m b) : u < f u := by
  obtain ⟨e, he, hc⟩ := firing_contracts_near hf.contDiff hf.stable₃
  let v := max u (b - e / 2)
  have huv : u ≤ v := le_max_left _ _
  have hvb : v < b := max_lt_iff.mpr ⟨hu.2, by linarith⟩
  have hv : v < f v := by
    have hv₁ : b - e < v := (by linarith : b - e < b - e / 2).trans_le (le_max_right _ _)
    linarith [hc v ⟨hv₁, by linarith⟩ b ⟨by linarith, by linarith⟩ hvb, hf.fixed₃]
  by_contra! h
  let g := fun z => f z - z
  have hgc : Continuous g := hf.contDiff.continuous.sub continuous_id
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc huv hgc.continuousOn
    (show 0 ∈ Icc (g u) (g v) from ⟨sub_nonpos.mpr h, sub_nonneg.mpr hv.le⟩)
  have hzm := hu.1.trans_le hz.1
  have hzb := hz.2.trans_lt hvb
  rcases hf.fixed_only z ⟨(hf.lt₁₂.trans hzm).le, hzb.le⟩ (sub_eq_zero.mp hz0) with h | h | h
  · linarith [hf.lt₁₂]
  · linarith
  · linarith

private theorem firing_below_id {f : ℝ → ℝ} {a m b : ℝ} (hf : IsBistable f a m b)
    {u : ℝ} (hu : u ∈ Ioo a m) : f u < u := by
  obtain ⟨e, he, hc⟩ := firing_contracts_near hf.contDiff hf.stable₁
  let v := min u (a + e / 2)
  have hvu : v ≤ u := min_le_left _ _
  have hva : a < v := lt_min hu.1 (by linarith)
  have hv : f v < v := by
    have hv₂ : v < a + e := (min_le_right _ _).trans_lt (by linarith)
    linarith [hc a ⟨by linarith, by linarith⟩ v ⟨by linarith, hv₂⟩ hva, hf.fixed₁]
  by_contra! h
  let g := fun z => z - f z
  have hgc : Continuous g := continuous_id.sub hf.contDiff.continuous
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hvu hgc.continuousOn
    (show 0 ∈ Icc (g u) (g v) from ⟨sub_nonpos.mpr h, sub_nonneg.mpr hv.le⟩)
  have hza := hva.trans_le hz.1
  have hzm := hz.2.trans_lt hu.2
  rcases hf.fixed_only z ⟨hza.le, (hzm.trans hf.lt₂₃).le⟩ (sub_eq_zero.mp hz0).symm
    with h | h | h
  · linarith
  · linarith
  · linarith [hf.lt₂₃]

private noncomputable def rightStep (k b : ℝ) (x : ℝ) : ℝ := if 0 < x then k else b

private noncomputable def leftStep (a k : ℝ) (x : ℝ) : ℝ := if x < 0 then k else a

private theorem rightStep_measurable (k b : ℝ) : Measurable (rightStep k b) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

private theorem leftStep_measurable (a k : ℝ) : Measurable (leftStep a k) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

private theorem speed_bounds {w f : ℝ → ℝ} {a m b : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    {k r : ℝ} (hk : k ∈ Ioo a m) (hr : r ∈ Ioo m b) :
    ∃ C > 0, relax C (convolution w (rightStep (f k) b)) 0 < k ∧
      r < relax (-C) (convolution w (leftStep a (f r))) 0 := by
  have hab := hf.lt₁₂.le.trans hf.lt₂₃.le
  have hkb := firing_mem_Icc hf ⟨hk.1.le, (hk.2.trans hf.lt₂₃).le⟩
  have hrb := firing_mem_Icc hf ⟨(hf.lt₁₂.trans hr.1).le, hr.2.le⟩
  have hRbm x : rightStep (f k) b x ∈ Icc a b := by
    unfold rightStep
    split
    · exact hkb
    · exact ⟨hab, le_rfl⟩
  have hLbm x : leftStep a (f r) x ∈ Icc a b := by
    unfold leftStep
    split
    · exact hrb
    · exact ⟨le_rfl, hab⟩
  have hR := rightStep_measurable (f k) b
  have hL := leftStep_measurable a (f r)
  have hRtop : Tendsto (rightStep (f k) b) atTop (𝓝 (f k)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (ite_eq_left hx).symm
  have hLbot : Tendsto (leftStep a (f r)) atBot (𝓝 (f r)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    exact (ite_eq_left hx).symm
  have hRT := convolution_tendsto_const hw hR (fun x => norm_le_of_mem_Icc (hRbm x))
    (fun y => hRtop.comp (tendsto_atTop_add_const_right _ (-y) tendsto_id))
  have hLT := convolution_tendsto_const hw hL (fun x => norm_le_of_mem_Icc (hLbm x))
    (fun y => hLbot.comp (tendsto_atBot_add_const_right _ (-y) tendsto_id))
  obtain ⟨L, hLip⟩ := bounded_convolution_lipschitz hw
    ((abs_nonneg a).trans (le_max_left |a| |b|))
  have hright := relax_tendsto_const
    (l := atTop) (c := id) ((hLip hR (fun x => norm_le_of_mem_Icc (hRbm x))).continuous.measurable)
    (fun x => norm_le_of_mem_Icc (convolution_mem_Icc hw hR hRbm x)) (fun _ => 0)
    (fun t ht => hRT.comp (by simpa only [zero_add, id_eq] using
      tendsto_id.atTop_mul_const ht))
  have hleft := relax_tendsto_const
    (l := atTop) (c := fun c : ℝ => -c)
    ((hLip hL (fun x => norm_le_of_mem_Icc (hLbm x))).continuous.measurable)
    (fun x => norm_le_of_mem_Icc (convolution_mem_Icc hw hL hLbm x)) (fun _ => 0)
    (fun t ht => hLT.comp (by simpa only [zero_add] using
      tendsto_neg_atTop_atBot.atBot_mul_const ht))
  have he := (hright.eventually (gt_mem_nhds (firing_below_id hf hk))).and
    ((hleft.eventually (lt_mem_nhds (firing_above_id hf hr))).and (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨C, hC⟩ := he.exists
  exact ⟨C, hC.2.2, hC.1, hC.2.1⟩

private theorem relax_convolution_shift {w g : ℝ → ℝ} (c x : ℝ) :
    relax c (convolution w (fun y => g (x + y))) 0 = relax c (convolution w g) x := by
  simp only [relax, convolution, zero_add, ← add_sub_assoc]

-- Extend by the stable states outside the interval. The speed coordinate of the
-- fixed-point map adjusts the value at zero, with the step bounds excluding saturation.
private theorem finiteProfile {w f : ℝ → ℝ} {a m b C R : ℝ} {L : NNReal}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (hL : ∀ {g : ℝ → ℝ}, Measurable g → (∀ x, ‖g x‖ ≤ max |a| |b|) →
      LipschitzWith L (convolution w g))
    (hC : 0 < C) (hR : 0 ≤ R) {k r : ℝ} (hk : k ∈ Ioo a m) (hr : r ∈ Ioo m b)
    (hCR : relax C (convolution w (rightStep (f k) b)) 0 < k)
    (hCL : r < relax (-C) (convolution w (leftStep a (f r))) 0) :
    ∃ c ∈ Icc (-C) C, ∃ U ∈ profileSet a b L, U 0 = m ∧
      ∀ x, U x = relax c (convolution w (f ∘ extendProfile a b R U)) x := by
  let S := Icc (-C) C ×ˢ profileSet a b L
  have hScompact : IsCompact S := isCompact_Icc.prod (profileSet_compact a b L)
  let instCompactS : CompactSpace S := isCompact_iff_compactSpace.mp hScompact
  have hab := hf.lt₁₂.le.trans hf.lt₂₃.le
  have hSnonempty : S.Nonempty :=
    ⟨(0, ContinuousMap.const ℝ a), ⟨by linarith, hC.le⟩,
      ⟨fun _ => ⟨le_rfl, hab⟩, fun _ _ _ => le_rfl, (LipschitzWith.const a).weaken
        (show (0 : NNReal) ≤ L from bot_le)⟩⟩
  let G (z : S) := f ∘ extendProfile a b R z.val.2
  have hext (z : S) := extendProfile_properties z.property.2.2.1 z.property.2.1 (R := R)
  have hGb (z : S) (x : ℝ) : G z x ∈ Icc a b := firing_mem_Icc hf ((hext z).1 x)
  have hGa (z : S) : Antitone (G z) :=
    fun x y hxy => (firing_strictMonoOn hf).monotoneOn
      ((hext z).1 y) ((hext z).1 x) ((hext z).2 hxy)
  have hGm (z : S) : Measurable (G z) := (hGa z).measurable
  have hWb z := convolution_mem_Icc hw (hGm z) (hGb z)
  have hWL (z : S) := hL (hGm z) (fun x => norm_le_of_mem_Icc (hGb z x))
  let V (z : S) (x : ℝ) := relax z.val.1 (convolution w (G z)) x
  have hVb z x := relax_mem_Icc z.val.1 x (g := convolution w (G z))
    (hWL z).continuous.measurable (hWb z)
  have hVL (z : S) : LipschitzWith L (V z) :=
    relax_lipschitz _ (hWL z) (fun x => norm_le_of_mem_Icc (hWb z x))
  let Vc (z : S) : C(ℝ, ℝ) := ⟨V z, (hVL z).continuous⟩
  have hVc (z : S) : Vc z ∈ profileSet a b L :=
    ⟨hVb z, relax_antitone _ (convolution_antitone hw (hGa z) (hGb z)) (hWb z), hVL z⟩
  have hVcont (x : ℝ) : Continuous (fun z : S => V z x) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hGc (y : ℝ) : Continuous (fun z : S => G z y) := by
      unfold G Function.comp extendProfile
      split
      · exact continuous_const
      · split
        · exact continuous_const
        · exact hf.contDiff.continuous.comp
            ((continuous_eval_const y).comp (continuous_snd.comp continuous_subtype_val))
    exact relax_tendsto (continuous_fst.comp continuous_subtype_val).continuousAt hWL
      (fun z y => norm_le_of_mem_Icc (hWb z y))
      (fun y => convolution_tendsto hw hGm (fun z x => norm_le_of_mem_Icc (hGb z x))
        (Eventually.of_forall fun x => (hGc x).continuousAt) y) x
  let Vsub : S → profileSet a b L := fun z => ⟨Vc z, hVc z⟩
  have hfam : Continuous (fun z : profileSet a b L => ((z.val : C(ℝ, ℝ)) : ℝ → ℝ)) :=
    continuous_pi fun x => (continuous_eval_const x).comp continuous_subtype_val
  let instCompactProfiles : CompactSpace (profileSet a b L) :=
    isCompact_iff_compactSpace.mp (profileSet_compact a b L)
  have hemb := hfam.isClosedEmbedding (by
    intro x y hxy
    exact Subtype.ext (ContinuousMap.ext fun t => congrFun hxy t))
  have hVsub : Continuous Vsub := hemb.isInducing.continuous_iff.mpr (continuous_pi hVcont)
  have hVC : Continuous Vc := continuous_subtype_val.comp hVsub
  let bias (z : S) := z.val.1 + V z 0 - m
  let F (z : S) : S := ⟨(min C (max (-C) (bias z)), Vc z),
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩, hVc z⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk _ hVC
    exact continuous_const.min (continuous_const.max
      (((continuous_fst.comp continuous_subtype_val).add (hVcont 0)).sub continuous_const))
  obtain ⟨z, hz⟩ := MathlibExt.Analysis.SchauderTychonoff.exists_fixedPoint hSnonempty
    ((convex_Icc (-C) C).prod (profileSet_convex a b L)) F hF
  let c := z.val.1
  let U := z.val.2
  have hUf (x : ℝ) : U x = V z x :=
    (congrArg (fun y : S => y.val.2 x) hz).symm
  have hfix : min C (max (-C) (c + U 0 - m)) = c := by
    rw [hUf 0]
    exact congrArg (fun y : S => y.val.1) hz
  have hc : c ∈ Icc (-C) C := z.property.1
  have hUb (x : ℝ) : U x ∈ Icc a b := z.property.2.1 x
  have hAnti : Antitone U := z.property.2.2.1
  have hUpper : c < C := by
    refine hc.2.lt_of_ne fun he => ?_
    have hUm : m ≤ U 0 := by
      by_contra! hd
      have hlt : max (-C) (c + U 0 - m) < C := max_lt_iff.mpr ⟨by linarith, by linarith⟩
      linarith [(min_le_right C _).trans_lt hlt]
    have hcompare (x : ℝ) (h : ∀ y > 0, extendProfile a b R U (x + y) ≤ k) : U x < k := by
      rw [hUf x]
      change relax c (convolution w (G z)) x < k
      rw [he, ← relax_convolution_shift]
      refine (convolution_relax_le_of_le hw ((hGm z).comp (measurable_const.add measurable_id))
        (rightStep_measurable _ _) (fun y => hGb z (x + y)) (fun y => ?_)
        (fun y => ?_)).trans_lt hCR
      · unfold rightStep
        split
        · exact firing_mem_Icc hf ⟨hk.1.le, (hk.2.trans hf.lt₂₃).le⟩
        · exact ⟨hab, le_rfl⟩
      · by_cases hy : 0 < y
        · rw [rightStep, ite_eq_left hy]
          exact (firing_strictMonoOn hf).monotoneOn
            ((hext z).1 (x + y)) ⟨hk.1.le, (hk.2.trans hf.lt₂₃).le⟩ (h y hy)
        · rw [rightStep, ite_eq_right hy]
          exact (hGb z (x + y)).2
    have hUR : U R < k := hcompare R fun y hy => by
      simp only [extendProfile, ite_eq_right (by linarith : ¬ R + y < -R),
        ite_eq_left (by linarith : R < R + y)]
      exact hk.1.le
    obtain ⟨x, hx, hxk⟩ := intermediate_value_Icc' hR U.continuous.continuousOn
      (show k ∈ Icc (U R) (U 0) from ⟨hUR.le, hk.2.le.trans hUm⟩)
    have hxmem : extendProfile a b R U x = k := by
      simpa [extendProfile, not_lt_of_ge (by linarith [hx.1] : -R ≤ x),
        not_lt_of_ge hx.2] using hxk
    exact (hcompare x fun y hy => hxmem ▸ (hext z).2 (by linarith : x ≤ x + y)).ne hxk
  have hLower : -C < c := by
    refine hc.1.lt_of_ne fun he => ?_
    have hUm : U 0 ≤ m := by
      by_contra! hd
      have hgt : -C < min C (max (-C) (c + U 0 - m)) :=
        lt_min (by linarith) ((by linarith : -C < c + U 0 - m).trans_le (le_max_right _ _))
      linarith
    have hcompare (x : ℝ) (h : ∀ y < 0, r ≤ extendProfile a b R U (x + y)) : r < U x := by
      rw [hUf x]
      change r < relax c (convolution w (G z)) x
      rw [← he, ← relax_convolution_shift]
      refine hCL.trans_le (convolution_relax_le_of_le hw (leftStep_measurable _ _)
        ((hGm z).comp (measurable_const.add measurable_id)) (fun y => ?_)
        (fun y => hGb z (x + y)) (fun y => ?_))
      · unfold leftStep
        split
        · exact firing_mem_Icc hf ⟨(hf.lt₁₂.trans hr.1).le, hr.2.le⟩
        · exact ⟨le_rfl, hab⟩
      · by_cases hy : y < 0
        · rw [leftStep, ite_eq_left hy]
          exact (firing_strictMonoOn hf).monotoneOn
            ⟨(hf.lt₁₂.trans hr.1).le, hr.2.le⟩ ((hext z).1 (x + y)) (h y hy)
        · rw [leftStep, ite_eq_right hy]
          exact (hGb z (x + y)).1
    have hUR : r < U (-R) := hcompare (-R) fun y hy => by
      simp only [extendProfile, ite_eq_left (by linarith : -R + y < -R)]
      exact hr.2.le
    obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc' (neg_nonpos.mpr hR) U.continuous.continuousOn
      (show r ∈ Icc (U 0) (U (-R)) from ⟨hUm.trans hr.1.le, hUR.le⟩)
    have hxmem : extendProfile a b R U x = r := by
      simpa [extendProfile, not_lt_of_ge hx.1,
        not_lt_of_ge (hx.2.trans hR)] using hxr
    exact (hcompare x fun y hy => hxmem ▸ (hext z).2 (by linarith : x + y ≤ x)).ne hxr.symm
  have hm : U 0 = m := by
    have hlt : min C (max (-C) (c + U 0 - m)) < C := hfix.symm ▸ hUpper
    have hmaxLt := (min_lt_iff.mp hlt).resolve_left (lt_irrefl C)
    rw [min_eq_right hmaxLt.le] at hfix
    have hgt : -C < max (-C) (c + U 0 - m) := hfix.symm ▸ hLower
    have hlt' := (lt_max_iff.mp hgt).resolve_left (lt_irrefl (-C))
    rw [max_eq_right hlt'.le] at hfix
    linarith
  exact ⟨c, hc, U, z.property.2, hm, hUf⟩

private theorem relax_ge_of_nonpos {c : ℝ} (hc : c ≤ 0) {g : ℝ → ℝ}
    (hg : Antitone g) {M : ℝ} (hb : ∀ x, ‖g x‖ ≤ M) (x : ℝ) :
    g x ≤ relax c g x := by
  have he : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * g x) = g x := by
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  rw [← he]
  refine integral_mono_ae ((integrableOn_exp_neg_Ioi 0).mul_const _)
    (relax_integrable c x hg.measurable hb) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_le_mul_of_nonneg_left (hg (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hc ht.le]))
    (Real.exp_pos _).le

private theorem convolution_linear_add {w f g : ℝ → ℝ} (hw : Integrable w)
    (hf : Measurable f) (hg : Measurable g) {M N : ℝ}
    (hfb : ∀ x, ‖f x‖ ≤ M) (hgb : ∀ x, ‖g x‖ ≤ N) (x : ℝ) :
    convolution w (fun t => f t + g t) x = convolution w f x + convolution w g x := by
  simp only [convolution, mul_add]
  exact integral_add (convolution_integrable hw hf hfb x)
    (convolution_integrable hw hg hgb x)

private theorem convolution_linear_sub {w f g : ℝ → ℝ} (hw : Integrable w)
    (hf : Measurable f) (hg : Measurable g) {M N : ℝ}
    (hfb : ∀ x, ‖f x‖ ≤ M) (hgb : ∀ x, ‖g x‖ ≤ N) (x : ℝ) :
    convolution w (fun t => f t - g t) x = convolution w f x - convolution w g x := by
  simp only [convolution, mul_sub]
  exact integral_sub (convolution_integrable hw hf hfb x)
    (convolution_integrable hw hg hgb x)

private theorem convolution_mono_ae {w f g : ℝ → ℝ} (hw : IsNeuralKernel w)
    (hf : Measurable f) (hg : Measurable g) {M N : ℝ}
    (hfb : ∀ x, ‖f x‖ ≤ M) (hgb : ∀ x, ‖g x‖ ≤ N) (hle : ∀ᵐ x, f x ≤ g x) (x : ℝ) :
    convolution w f x ≤ convolution w g x := by
  refine integral_mono_ae (convolution_integrable hw.integrable hf hfb x)
    (convolution_integrable hw.integrable hg hgb x) ?_
  have ht := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.tendsto_ae
  filter_upwards [ht.eventually hle] with t ht
  exact mul_le_mul_of_nonneg_left ht (hw.nonneg t)

private theorem convolution_translate {w g : ℝ → ℝ} (x y : ℝ) :
    convolution w (fun x => g (x + y)) x = convolution w g (x + y) := by
  simp only [convolution, add_sub_right_comm x]

private theorem convolution_atTop {w U : ℝ → ℝ} (hw : IsNeuralKernel w)
    (hU : Measurable U) {M l : ℝ} (hb : ∀ x, ‖U x‖ ≤ M) (ht : Tendsto U atTop (𝓝 l)) :
    Tendsto (convolution w U) atTop (𝓝 l) :=
  convolution_tendsto_const hw hU hb
    (fun t => ht.comp (tendsto_atTop_add_const_right _ (-t) tendsto_id))

private theorem convolution_atBot {w U : ℝ → ℝ} (hw : IsNeuralKernel w)
    (hU : Measurable U) {M l : ℝ} (hb : ∀ x, ‖U x‖ ≤ M) (ht : Tendsto U atBot (𝓝 l)) :
    Tendsto (convolution w U) atBot (𝓝 l) :=
  convolution_tendsto_const hw hU hb
    (fun t => ht.comp (tendsto_atBot_add_const_right _ (-t) tendsto_id))

private theorem harmonic_does_not_attain_positive_max {w F : ℝ → ℝ} (hw : IsNeuralKernel w)
    (hF : Continuous F) {M : ℝ} (hb : ∀ x, ‖F x‖ ≤ M)
    (he : ∀ x, convolution w F x = F x)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 0)) (x : ℝ) :
    F x ≤ 0 := by
  by_contra! hp
  have htail : ∀ᶠ y in cocompact ℝ, F y ≤ F x := by
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    exact ⟨hbot.eventually (Iic_mem_nhds hp), htop.eventually (Iic_mem_nhds hp)⟩
  obtain ⟨z, hz⟩ := hF.exists_forall_ge' x htail
  let S := {y : ℝ | F y = F z}
  have hSc : IsClosed S := isClosed_eq hF continuous_const
  have hS : S = univ := by
    refine kernel_eq_univ hw hSc ⟨z, rfl⟩ fun y hy s hs => ?_
    let q (t : ℝ) := w t * (F z - F (y - t))
    have hqi : Integrable q := by
      convert (hw.integrable.mul_const (F z)).sub
        (convolution_integrable hw.integrable hF.measurable hb y) using 1
      funext t
      simp only [q, mul_sub, Pi.sub_apply]
    have hqn (t : ℝ) : 0 ≤ q t := mul_nonneg (hw.nonneg t) (sub_nonneg.mpr (hz _))
    have hqc : Continuous q := by
      have hwc := kernel_continuous hw
      unfold q
      fun_prop
    have hq : (∫ t, q t) = 0 := by
      change F y = F z at hy
      simp_rw [q, mul_sub]
      rw [integral_sub (hw.integrable.mul_const (F z))
        (convolution_integrable hw.integrable hF.measurable hb y)]
      rw [integral_mul_const, hw.integral_eq_one, one_mul]
      change F z - convolution w F y = 0
      rw [he, hy, sub_self]
    have heq := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hqn hqi).mp hq)
      hqc continuous_zero
    have hzero : q s = 0 := congrFun heq s
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hs.ne')).symm
  have hconst : F = fun _ => F z := funext fun y =>
    (hS.symm ▸ mem_univ y : y ∈ S)
  rw [hconst] at htop
  exact (hp.trans_le (hz x)).ne' (tendsto_nhds_unique tendsto_const_nhds htop)

private theorem antitone_limits {U : ℝ → ℝ} {a b : ℝ} (hU : Antitone U)
    (hb : ∀ x, U x ∈ Icc a b) :
    Tendsto U atTop (𝓝 (⨅ x, U x)) ∧ Tendsto U atBot (𝓝 (⨆ x, U x)) :=
  ⟨tendsto_atTop_ciInf hU ⟨a, by rintro _ ⟨x, rfl⟩; exact (hb x).1⟩,
    tendsto_atTop_ciSup (f := fun x : ℝᵒᵈ => U x) (fun _ _ hxy => hU hxy)
      ⟨b, by rintro _ ⟨x, rfl⟩; exact (hb x).2⟩⟩

-- Smooth once by convolution. Applying the integral identity to the sum of the
-- smoothed profile and a translate forces equality in the convolution inequality.
private theorem antitone_supersolution_const {w U : ℝ → ℝ} (hw : IsNeuralKernel w)
    (hU : Antitone U) {a b : ℝ} (hUb : ∀ x, U x ∈ Icc a b)
    (hle : ∀ᵐ x, convolution w U x ≤ U x) :
    ∀ x y, U x = U y := by
  let lo := ⨅ x, U x
  let hi := ⨆ x, U x
  obtain ⟨hat, hab⟩ := antitone_limits hU hUb
  have hm (x : ℝ) : U x ∈ Icc lo hi := by
    refine ⟨le_of_tendsto hat ?_, ge_of_tendsto hab ?_⟩
    · filter_upwards [eventually_ge_atTop x] with y hy using hU hy
    · filter_upwards [eventually_le_atBot x] with y hy using hU hy
  let V := convolution w U
  have hVt : Tendsto V atTop (𝓝 lo) :=
    convolution_atTop hw hU.measurable (fun x => norm_le_of_mem_Icc (hUb x)) hat
  have hVb : Tendsto V atBot (𝓝 hi) :=
    convolution_atBot hw hU.measurable (fun x => norm_le_of_mem_Icc (hUb x)) hab
  have hVbm (x : ℝ) : V x ∈ Icc a b := convolution_mem_Icc hw hU.measurable hUb x
  obtain ⟨C, _, hC⟩ := convolution_hasDerivAt hw ((abs_nonneg a).trans (le_max_left _ _))
  obtain ⟨D, hDc, hD, _⟩ := hC hU.measurable (fun x => norm_le_of_mem_Icc (hUb x))
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hVa := convolution_antitone hw hU hUb
  have hVle (x : ℝ) : convolution w V x ≤ V x :=
    convolution_mono_ae hw hVc.measurable hU.measurable
      (fun y => norm_le_of_mem_Icc (hVbm y)) (fun y => norm_le_of_mem_Icc (hUb y)) hle x
  by_cases he : lo = hi
  · intro x y
    have hx := hm x
    have hy := hm y
    exact (le_antisymm (hx.2.trans_eq he.symm) hx.1).trans
      (le_antisymm (hy.2.trans_eq he.symm) hy.1).symm
  have hDneg : ∃ y, D y < 0 := by
    by_contra! hn
    have hder (x : ℝ) : deriv V x = 0 := by
      rw [(hD x).deriv]
      exact le_antisymm ((hD x).deriv ▸ hVa.deriv_nonpos) (hn x)
    have hconst : V = fun _ => V 0 := funext fun x =>
      is_const_of_deriv_eq_zero (fun y => (hD y).differentiableAt) hder x 0
    rw [hconst] at hVt hVb
    exact he ((tendsto_nhds_unique tendsto_const_nhds hVt).symm.trans
      (tendsto_nhds_unique tendsto_const_nhds hVb))
  obtain ⟨y, hy⟩ := hDneg
  have hVe (x : ℝ) : convolution w V x = V x := by
    refine (hVle x).eq_of_not_lt ?_
    intro hx
    let s := y - x
    let T (t : ℝ) := V t + V (t + s)
    let J (t : ℝ) := D t + D (t + s)
    have hJ (t : ℝ) : HasDerivAt T (J t) t := by
      have hd := (hD t).add ((hD (t + s)).comp t ((hasDerivAt_id t).add_const s))
      rw [mul_one] at hd
      exact hd
    have hJc : Continuous J := hDc.add (hDc.comp (continuous_id.add continuous_const))
    have hTa : Antitone T := fun _ _ h => add_le_add (hVa h) (hVa (add_le_add_left h s))
    have hTb (t : ℝ) : T t ∈ Icc (a + a) (b + b) :=
      ⟨add_le_add (hVbm t).1 (hVbm _).1, add_le_add (hVbm t).2 (hVbm _).2⟩
    have hJi := integrable_of_antitone_hasDerivAt hTa hTb hJc hJ
    have hTt : Tendsto T atTop (𝓝 (lo + lo)) :=
      hVt.add (hVt.comp (tendsto_atTop_add_const_right _ _ tendsto_id))
    have hTbot : Tendsto T atBot (𝓝 (hi + hi)) :=
      hVb.add (hVb.comp (tendsto_atBot_add_const_right _ _ tendsto_id))
    have hTc : Continuous T := continuous_iff_continuousAt.mpr fun t => (hJ t).continuousAt
    have hW (t : ℝ) : convolution w T t = convolution w V t + convolution w V (t + s) := by
      unfold T
      rw [convolution_linear_add (g := fun x => V (x + s)) hw.integrable hVc.measurable
        (hVc.comp (continuous_id.add continuous_const)).measurable
        (fun x => norm_le_of_mem_Icc (hVbm x)) (fun x => norm_le_of_mem_Icc (hVbm (x + s))),
        convolution_translate]
    have hTle (t : ℝ) : convolution w T t ≤ T t := by
      rw [hW]
      exact add_le_add (hVle t) (hVle (t + s))
    have hP t : HasDerivAt (fun t => T t * T t / 2) (T t * J t) t := by
      convert (((hJ t).mul (hJ t)).div_const 2) using 1
      ring
    have hbnd := fun t => norm_le_of_mem_Icc (hTb t)
    have hTi := hJi.bdd_mul hTc.aestronglyMeasurable (Eventually.of_forall hbnd)
    have hT' := integral_of_hasDerivAt_of_tendsto hP hTi
      ((hTbot.mul hTbot).div_const 2) ((hTt.mul hTt).div_const 2)
    have hWc : Continuous (convolution w T) := by
      rw [funext (convolution_eq w T)]
      exact convolution_continuous hw.integrable hTc.measurable hbnd
    have hWi := hJi.bdd_mul hWc.aestronglyMeasurable
      (Eventually.of_forall (fixedPoint_convolution_bound hw hTc.measurable hbnd))
    let B := fun t => (convolution w T t - T t) * J t
    have hBi : Integrable B := by
      convert hWi.sub hTi using 1
      funext t
      simp only [B, Pi.sub_apply, sub_mul]
    have hBn (t : ℝ) : 0 ≤ B t :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hTle t)) ((hJ t).deriv ▸ hTa.deriv_nonpos)
    have hB0 : (∫ t, B t) = 0 := by
      simp_rw [B, sub_mul]
      rw [integral_sub hWi hTi, integral_convolution_mul_deriv hw hTc hJc hJi hJ hTbot hTt hbnd,
        hT']
      ring
    have hBc : Continuous B :=
      (hWc.sub hTc).mul hJc
    have hBzero := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hBn hBi).mp hB0)
      hBc continuous_zero
    have hs : x + s = y := by dsimp [s]; ring
    have hJneg : J x < 0 := by
      have hx' : D x ≤ 0 := (hD x).deriv ▸ hVa.deriv_nonpos
      simp only [J, hs]
      linarith
    have hTgt : convolution w T x < T x := by
      rw [hW]
      exact add_lt_add_of_lt_of_le hx (hVle (x + s))
    exact (mul_pos_of_neg_of_neg (sub_neg.mpr hTgt) hJneg).ne' (congrFun hBzero x)
  have hmono (x y : ℝ) : V x ≤ V (x + y) := by
    let F := fun t => V t - V (t + y)
    have hFc : Continuous F := hVc.sub (hVc.comp (continuous_id.add continuous_const))
    have hFb t := norm_sub_le (V t) (V (t + y)) |>.trans
      (add_le_add (norm_le_of_mem_Icc (hVbm t)) (norm_le_of_mem_Icc (hVbm (t + y))))
    have hFwe (z : ℝ) : convolution w F z = F z := by
      unfold F
      rw [convolution_linear_sub (g := fun x => V (x + y)) hw.integrable hVc.measurable
        (hVc.comp (continuous_id.add continuous_const)).measurable
        (fun x => norm_le_of_mem_Icc (hVbm x)) (fun x => norm_le_of_mem_Icc (hVbm _)),
        convolution_translate, hVe, hVe]
    have hFt : Tendsto F atTop (𝓝 0) := by
      simpa only [sub_self, Function.comp_apply, id_eq, F] using
        hVt.sub (hVt.comp (tendsto_atTop_add_const_right _ _ tendsto_id))
    have hFb' : Tendsto F atBot (𝓝 0) := by
      simpa only [sub_self, Function.comp_apply, id_eq, F] using
        hVb.sub (hVb.comp (tendsto_atBot_add_const_right _ _ tendsto_id))
    exact sub_nonpos.mp (harmonic_does_not_attain_positive_max hw hFc hFb hFwe hFb' hFt x)
  have hconst : V = fun _ => V 0 := funext fun t => by
    have h₁ := hmono 0 t
    have h₂ := hmono t (-t)
    simp only [zero_add, add_neg_cancel] at h₁ h₂
    exact h₂.antisymm h₁
  rw [hconst] at hVt hVb
  exact (he ((tendsto_nhds_unique tendsto_const_nhds hVt).symm.trans
    (tendsto_nhds_unique tendsto_const_nhds hVb))).elim

private theorem no_constant_limit_of_nonpos {w f : ℝ → ℝ} {a m b : ℝ} {L : NNReal}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    {c R : ℕ → ℝ} {U : ℕ → C(ℝ, ℝ)}
    (hc : ∀ n, c n ≤ 0) (hR : ∀ n, 0 ≤ R n) (hRlim : Tendsto R atTop atTop)
    (hU : ∀ n, U n ∈ profileSet a b L) (hpin : ∀ n, U n 0 = m)
    (hfix : ∀ n x, U n x = relax (c n) (convolution w (f ∘ extendProfile a b (R n) (U n))) x) :
    ¬ ∀ x, Tendsto (fun n => U n x) atTop (𝓝 m) := by
  intro hlim
  let α := (m + b) / 2
  have hα : α ∈ Ioo m b := ⟨by dsimp [α]; linarith [hf.lt₂₃],
    by dsimp [α]; linarith [hf.lt₂₃]⟩
  let E (n : ℕ) := extendProfile a b (R n) (U n)
  have hE n := extendProfile_properties (hU n).2.1 (hU n).1 (R := R n)
  have hE0 (n : ℕ) : E n 0 = m := by
    simp only [E, extendProfile, ite_eq_right (by linarith [hR n] : ¬ (0 : ℝ) < -R n),
      ite_eq_right (not_lt_of_ge (hR n)), hpin]
  have hthreshold (n : ℕ) :
      ∃ z ∈ Icc (-R n) 0, U n z ≤ α ∧ ∀ x < z, α ≤ E n x := by
    by_cases hb : U n (-R n) ≤ α
    · exact ⟨-R n, ⟨le_rfl, by linarith [hR n]⟩, hb,
        fun x hx => by simpa only [E, extendProfile, ite_eq_left hx] using hα.2.le⟩
    · have hn : α ∈ Icc (U n 0) (U n (-R n)) :=
        ⟨(hpin n).symm ▸ hα.1.le, le_of_not_ge hb⟩
      obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc' (neg_nonpos.mpr (hR n))
        (U n).continuous.continuousOn hn
      have hEz : E n z = α := by
        simp only [E, extendProfile, ite_eq_right (not_lt_of_ge hz.1),
          ite_eq_right (not_lt_of_ge (hz.2.trans (hR n))), hz']
      exact ⟨z, hz, hz'.le, fun x hx => hEz ▸ (hE n).2 hx.le⟩
  choose z hzb hUz hEleft using hthreshold
  have hzt : Tendsto z atTop atBot := by
    refine tendsto_atBot.mpr fun t => ?_
    let x := min t 0
    filter_upwards [hRlim.eventually (eventually_ge_atTop (-x)),
      (hlim x).eventually (gt_mem_nhds hα.1)] with n hn hnx
    have he : E n x = U n x := by
      have hx : x ≤ 0 := min_le_right _ _
      simp only [E, extendProfile, ite_eq_right (by linarith : ¬ x < -R n),
        ite_eq_right (by linarith [hR n] : ¬ R n < x)]
    exact (le_of_not_gt fun h => (not_le_of_gt hnx) (he ▸ hEleft n x h)).trans
      (min_le_left _ _)
  let Vn (n : ℕ) : C(ℝ, ℝ) :=
    ⟨fun x => U n (x + z n), (U n).continuous.comp (continuous_id.add continuous_const)⟩
  let d (n : ℕ) := Real.exp (-R n - z n)
  have hmem (n : ℕ) : (d n, Vn n) ∈ Icc (0 : ℝ) 1 ×ˢ profileSet a b L := by
    refine ⟨⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hzb n).1)⟩,
      fun x => (hU n).1 _, fun _ _ hxy => (hU n).2.1 (add_le_add_left hxy _), ?_⟩
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    change dist (U n (x + z n)) (U n (y + z n)) ≤ _
    simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using
      (hU n).2.2.dist_le_mul (x + z n) (y + z n)
  obtain ⟨p, hp, φ, hφ, hseq⟩ :=
    (isCompact_Icc.prod (profileSet_compact a b L)).tendsto_subseq hmem
  have hd : Tendsto (fun n => d (φ n)) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hseq
  have hV (x : ℝ) : Tendsto (fun n => Vn (φ n) x) atTop (𝓝 (p.2 x)) :=
    ((continuous_eval_const x).comp continuous_snd).continuousAt.tendsto.comp hseq
  let A (x : ℝ) := if Real.exp x < p.1 then b else p.2 x
  have hAb (x : ℝ) : A x ∈ Icc a b := by
    unfold A
    split
    · exact ⟨(hf.lt₁₂.trans hf.lt₂₃).le, le_rfl⟩
    · exact hp.2.1 x
  have hAa : Antitone A := by
    intro x y hxy
    by_cases hx : Real.exp x < p.1
    · simpa only [A, ite_eq_left hx] using (hAb y).2
    · have hy : ¬ Real.exp y < p.1 := fun h => hx ((Real.exp_le_exp.mpr hxy).trans_lt h)
      simpa only [A, ite_eq_right hx, ite_eq_right hy] using hp.2.2.1 hxy
  let B (n : ℕ) (x : ℝ) := E (φ n) (x + z (φ n))
  have hBn (n : ℕ) : Antitone (B n) :=
    fun _ _ hxy => (hE (φ n)).2 (add_le_add_left hxy _)
  have hBb (n : ℕ) (x : ℝ) : B n x ∈ Icc a b := (hE (φ n)).1 _
  have hbound (x : ℝ) : ∀ᶠ n in atTop, x + z (φ n) ≤ 0 := by
    filter_upwards [(hzt.comp hφ.tendsto_atTop).eventually (eventually_le_atBot (-x))] with n hn
    change z (φ n) ≤ -x at hn
    linarith
  have hB (x : ℝ) (hx : Real.exp x ≠ p.1) :
      Tendsto (fun n => B n x) atTop (𝓝 (A x)) := by
    rcases hx.lt_or_gt with h | h
    · simp only [A, ite_eq_left h]
      apply tendsto_const_nhds.congr'
      filter_upwards [hd.eventually (lt_mem_nhds h)] with n hn
      have hval : x + z (φ n) < -R (φ n) := by
        have hh : Real.exp x < Real.exp (-R (φ n) - z (φ n)) := hn
        have := Real.exp_lt_exp.mp hh
        linarith
      simp only [B, E, extendProfile, ite_eq_left hval]
    · simp only [A, ite_eq_right (not_lt_of_ge h.le)]
      apply (hV x).congr'
      filter_upwards [hd.eventually (gt_mem_nhds h), hbound x] with n hn hn0
      have hval : -R (φ n) ≤ x + z (φ n) := by
        have hh : Real.exp (-R (φ n) - z (φ n)) < Real.exp x := hn
        have := Real.exp_lt_exp.mp hh
        linarith
      change U (φ n) (x + z (φ n)) = _
      simp only [B, E, extendProfile, ite_eq_right (not_lt_of_ge hval),
        ite_eq_right (not_lt_of_ge (hn0.trans (hR _)))]
  have hae : ∀ᵐ x : ℝ, Real.exp x ≠ p.1 := by
    have hh : {x : ℝ | Real.exp x = p.1}.Subsingleton :=
      fun x hx y hy => Real.exp_injective (hx.trans hy.symm)
    rw [ae_iff]
    simpa only [not_ne_iff] using hh.countable.measure_zero volume
  have hm (x : ℝ) (hx : Real.exp x ≠ p.1) : m ≤ A x := by
    apply ge_of_tendsto (hB x hx)
    filter_upwards [hbound x] with n hn
    exact (hE0 (φ n)).symm.trans_le ((hE (φ n)).2 hn)
  have hrel (x : ℝ) (hx : Real.exp x ≠ p.1) : convolution w (f ∘ A) x ≤ A x := by
    have hfmeas (n : ℕ) : Measurable (f ∘ B n) :=
      hf.contDiff.continuous.measurable.comp (hBn n).measurable
    have hconv := convolution_tendsto (g := f ∘ A) (l := atTop) hw hfmeas
      (fun n y => firing_norm_le hf (hBb n y))
      (by
        filter_upwards [hae] with y hy
        exact hf.contDiff.continuous.continuousAt.tendsto.comp (hB y hy)) x
    apply le_of_tendsto_of_tendsto hconv (hB x hx)
    filter_upwards [hbound x] with n hn
    have hfanti : Antitone (f ∘ E (φ n)) :=
      fun i j hij => (firing_strictMonoOn hf).monotoneOn ((hE _).1 j) ((hE _).1 i)
        ((hE _).2 hij)
    have hfbound (t : ℝ) : f (E (φ n) t) ∈ Icc a b := firing_mem_Icc hf ((hE _).1 t)
    have hle := relax_ge_of_nonpos (hc (φ n)) (convolution_antitone hw hfanti hfbound)
      (fun t => norm_le_of_mem_Icc (convolution_mem_Icc hw hfanti.measurable hfbound t))
      (x + z (φ n))
    have hshift : convolution w (f ∘ B n) x = convolution w (f ∘ E (φ n)) (x + z (φ n)) :=
      convolution_translate (w := w) (g := f ∘ E (φ n)) x (z (φ n))
    rw [hshift]
    by_cases h : x + z (φ n) < -R (φ n)
    · have he : B n x = b := by simp only [B, E, extendProfile, ite_eq_left h]
      rw [he]
      exact (convolution_mem_Icc hw hfanti.measurable hfbound _).2
    · have hu : B n x = U (φ n) (x + z (φ n)) := by
        simp only [B, E, extendProfile, ite_eq_right h,
          ite_eq_right (not_lt_of_ge (hn.trans (hR _)))]
      rw [hu, hfix]
      exact hle
  have hle (x : ℝ) : convolution w A x ≤ convolution w (f ∘ A) x := by
    apply convolution_mono_ae hw hAa.measurable
      (hf.contDiff.continuous.measurable.comp hAa.measurable)
      (fun t => norm_le_of_mem_Icc (hAb t)) (fun t => firing_norm_le hf (hAb t)) ?_ x
    filter_upwards [hae] with t ht
    change A t ≤ f (A t)
    rcases (hm t ht).eq_or_lt with h | h
    · rw [← h, hf.fixed₂]
    rcases (hAb t).2.eq_or_lt with h' | h'
    · rw [h', hf.fixed₃]
    exact (firing_above_id hf ⟨h, h'⟩).le
  have hconst := antitone_supersolution_const hw hAa hAb
    (by filter_upwards [hae] with t ht using (hle t).trans (hrel t ht))
  obtain ⟨x, hx, hx'⟩ : ∃ x < 0, Real.exp x ≠ p.1 := by
    by_cases h : Real.exp (-1) = p.1
    · exact ⟨-2, by norm_num, fun hh => (by norm_num : (-2 : ℝ) ≠ -1)
        (Real.exp_injective (hh.trans h.symm))⟩
    · exact ⟨-1, by norm_num, h⟩
  obtain ⟨y, hy, hy'⟩ : ∃ y > 0, Real.exp y ≠ p.1 := by
    by_cases h : Real.exp 1 = p.1
    · exact ⟨2, by norm_num, fun hh => (by norm_num : (2 : ℝ) ≠ 1)
        (Real.exp_injective (hh.trans h.symm))⟩
    · exact ⟨1, by norm_num, h⟩
  have hl : α ≤ A x := ge_of_tendsto (hB x hx') (Eventually.of_forall fun n =>
    hEleft (φ n) _ (by linarith))
  have hright : A y ≤ α := by
    apply le_of_tendsto (hB y hy')
    filter_upwards [hbound y] with n hn
    have he : B n y = U (φ n) (y + z (φ n)) := by
      simp only [B, E, extendProfile,
        ite_eq_right (by linarith [(hzb (φ n)).1] : ¬ y + z (φ n) < -R (φ n)),
        ite_eq_right (not_lt_of_ge (hn.trans (hR _)))]
    rw [he]
    exact ((hU (φ n)).2.1 (by linarith : z (φ n) ≤ y + z (φ n))).trans (hUz _)
  have hA : A = fun _ => α :=
    funext fun t => (hconst t x).trans (le_antisymm ((hconst x y).trans_le hright) hl)
  have hh := hrel x hx'
  rw [hA] at hh
  simp only [convolution, Function.comp_apply, integral_mul_const, hw.integral_eq_one, one_mul]
    at hh
  exact (firing_above_id hf hα).not_ge hh

private def reflect (f : ℝ → ℝ) (x : ℝ) : ℝ := -f (-x)

private theorem deriv_reflect {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (reflect f) x = deriv f (-x) := by
  change deriv (-(f ∘ fun y : ℝ => -y)) x = _
  simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using
    (((hf (-x)).hasDerivAt.comp x ((hasDerivAt_id x).neg)).neg).deriv

private theorem bistable_reflect {f : ℝ → ℝ} {a m b : ℝ} (hf : IsBistable f a m b) :
    IsBistable (reflect f) (-b) (-m) (-a) := by
  have hd := hf.contDiff.differentiable one_ne_zero
  refine ⟨(hf.contDiff.comp contDiff_id.neg).neg, ?_, neg_lt_neg hf.lt₂₃, neg_lt_neg hf.lt₁₂,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [deriv_reflect hd]
    exact hf.deriv_pos _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · simp only [reflect, neg_neg, hf.fixed₃]
  · simp only [reflect, neg_neg, hf.fixed₂]
  · simp only [reflect, neg_neg, hf.fixed₁]
  · intro x hx h
    change -f (-x) = x at h
    have he : f (-x) = -x := by linarith
    rcases hf.fixed_only (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ he with h | h | h
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
  · simpa only [deriv_reflect hd, neg_neg] using hf.stable₃
  · simpa only [deriv_reflect hd, neg_neg] using hf.stable₁

private theorem reflect_convolution {w g : ℝ → ℝ} (hw : IsNeuralKernel w) :
    convolution w (reflect g) = reflect (convolution w g) := by
  funext x
  have he := integral_neg_eq_self (fun s => w s * g (-x - s)) volume
  simp only [reflect, convolution, mul_neg, integral_neg, neg_sub, hw.even, sub_neg_eq_add]
    at he ⊢
  simpa only [show ∀ s : ℝ, -x + s = s - x from fun s => by ring] using congrArg Neg.neg he

private theorem relax_reflect (c : ℝ) (g : ℝ → ℝ) :
    relax (-c) (reflect g) = reflect (relax c g) := by
  funext x
  simp only [relax, reflect, neg_mul, neg_add, mul_neg, integral_neg, neg_neg]

private theorem extendProfile_reflect {a b R : ℝ} (hR : 0 ≤ R) (U : ℝ → ℝ) :
    extendProfile (-b) (-a) R (reflect U) = reflect (extendProfile a b R U) := by
  funext x
  by_cases hx : x < -R
  · simp [extendProfile, reflect, hx, show ¬ -x < -R by linarith,
      show R < -x by linarith]
  by_cases hy : R < x
  · simp [extendProfile, reflect, hx, hy, show -x < -R by linarith]
  simp [extendProfile, reflect, hx, hy, show ¬ -x < -R by linarith,
    show ¬ R < -x by linarith]

private theorem profileSet_reflect {a b : ℝ} {L : NNReal} {U : C(ℝ, ℝ)}
    (hU : U ∈ profileSet a b L) :
    (⟨reflect U, (U.continuous.comp continuous_neg).neg⟩ : C(ℝ, ℝ)) ∈
      profileSet (-b) (-a) L := by
  refine ⟨fun x => ⟨neg_le_neg (hU.1 (-x)).2, neg_le_neg (hU.1 (-x)).1⟩, ?_, ?_⟩
  · intro x y hxy
    exact neg_le_neg (hU.2.1 (neg_le_neg hxy))
  · apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    change dist (-U (-x)) (-U (-y)) ≤ _
    simpa only [dist_neg_neg] using
      hU.2.2.dist_le_mul (-x) (-y)

private theorem no_constant_limit {w f : ℝ → ℝ} {a m b : ℝ} {L : NNReal}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    {c R : ℕ → ℝ} {U : ℕ → C(ℝ, ℝ)}
    (hR : ∀ n, 0 ≤ R n) (hRlim : Tendsto R atTop atTop)
    (hU : ∀ n, U n ∈ profileSet a b L) (hpin : ∀ n, U n 0 = m)
    (hfix : ∀ n x, U n x = relax (c n) (convolution w (f ∘ extendProfile a b (R n) (U n))) x) :
    ¬ ∀ x, Tendsto (fun n => U n x) atTop (𝓝 m) := by
  intro hlim
  by_cases hc : ∃ᶠ n in atTop, c n ≤ 0
  · obtain ⟨φ, hφ, hc⟩ := extraction_of_frequently_atTop hc
    exact no_constant_limit_of_nonpos hw hf hc (fun n => hR (φ n))
      (hRlim.comp hφ.tendsto_atTop) (fun n => hU (φ n)) (fun n => hpin (φ n))
      (fun n => hfix (φ n)) (fun x => (hlim x).comp hφ.tendsto_atTop)
  have hc' : ∀ᶠ n in atTop, 0 < c n := by
    filter_upwards [not_frequently.mp hc] with n hn using lt_of_not_ge hn
  obtain ⟨φ, hφ, hφs⟩ := extraction_of_frequently_atTop hc'.frequently
  let V (n : ℕ) : C(ℝ, ℝ) :=
    ⟨reflect (U (φ n)), ((U (φ n)).continuous.comp continuous_neg).neg⟩
  have hvfix n x :
      V n x = relax (-c (φ n))
        (convolution w (reflect f ∘ extendProfile (-b) (-a) (R (φ n)) (V n))) x := by
    change -U (φ n) (-x) = _
    have he :
        reflect f ∘ extendProfile (-b) (-a) (R (φ n)) (V n) =
          reflect (f ∘ extendProfile a b (R (φ n)) (U (φ n))) := by
      change reflect f ∘ extendProfile (-b) (-a) (R (φ n)) (reflect (U (φ n))) = _
      rw [extendProfile_reflect (hR (φ n))]
      funext y
      simp only [Function.comp_apply, reflect, neg_neg]
    rw [he, reflect_convolution hw, relax_reflect, reflect, hfix]
  exact no_constant_limit_of_nonpos hw (bistable_reflect hf)
    (fun n => neg_nonpos.mpr (hφs n).le) (fun n => hR (φ n))
    (hRlim.comp hφ.tendsto_atTop) (fun n => profileSet_reflect (hU (φ n)))
    (fun n => by change -U (φ n) (-0) = _; rw [neg_zero, hpin]) hvfix
    (fun x => ((hlim (-x)).comp hφ.tendsto_atTop).neg)

private theorem relax_hasDerivAt {g D : ℝ → ℝ} {M C : ℝ} (hg : Continuous g)
    (hD : Continuous D) (hd : ∀ x, HasDerivAt g (D x) x)
    (hgb : ∀ x, ‖g x‖ ≤ M) (hdb : ∀ x, ‖D x‖ ≤ C) (c x : ℝ) :
    ∃ d, HasDerivAt (relax c g) d x ∧ c * d = relax c g x - g x := by
  let F := fun z t : ℝ => Real.exp (-t) * g (z + c * t)
  let J := fun z t : ℝ => Real.exp (-t) * D (z + c * t)
  have hj (z t : ℝ) : HasDerivAt (fun y => F y t) (J z t) z := by
    simpa only [F, J, mul_one, Function.comp_apply, id_eq] using
      ((hd (z + c * t)).comp z ((hasDerivAt_id z).add_const (c * t))).const_mul (Real.exp (-t))
  have hjb (z t : ℝ) : ‖J z t‖ ≤ Real.exp (-t) * C := by
    unfold J
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hdb _) (Real.exp_pos _).le
  have hmeas (z : ℝ) : Continuous (F z) := by unfold F; fun_prop
  have hjm (z : ℝ) : Continuous (J z) := by unfold J; fun_prop
  obtain ⟨hi, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := J)
    (s := univ) (x₀ := x) (bound := fun t => Real.exp (-t) * C) univ_mem
    (Eventually.of_forall fun y => (hmeas y).aestronglyMeasurable)
    (relax_integrable c x hg.measurable hgb) (hjm x).aestronglyMeasurable
    (Eventually.of_forall fun t y _ => hjb y t)
    ((integrableOn_exp_neg_Ioi 0).mul_const C)
    (Eventually.of_forall fun t y _ => hj y t)
  have htime (t : ℝ) :
      HasDerivAt (F x) (c * J x t - F x t) t := by
    have hxp := ((hasDerivAt_id t).const_mul c).const_add x
    have he := (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
    have hp := he.mul ((hd (x + c * t)).comp t hxp)
    change HasDerivAt (F x) _ t at hp
    convert hp using 1
    simp only [F, J, Function.comp_apply, id_eq]
    ring
  have hF0 : Tendsto (F x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (g := fun t : ℝ => Real.exp (-t) * M)
    · intro t
      simp only [F, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hgb _) (Real.exp_pos _).le
    · simpa only [zero_mul, Function.comp_apply] using
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const M
  have htimeI : IntegrableOn (fun t => c * J x t - F x t) (Ioi 0) := by
    exact (hi.const_mul c).sub (relax_integrable c x hg.measurable hgb)
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => htime t) htimeI hF0
  have hi' : (∫ t in Ioi (0 : ℝ), c * J x t - F x t) =
      c * (∫ t in Ioi (0 : ℝ), J x t) - relax c g x := by
    simpa only [Pi.sub_apply, integral_const_mul, relax, F] using
      integral_sub (hi.const_mul c) (relax_integrable c x hg.measurable hgb)
  refine ⟨_, hder, ?_⟩
  rw [hi'] at ht
  simp only [F, neg_zero, Real.exp_zero, mul_zero, add_zero, one_mul, zero_sub] at ht
  linarith

private theorem relax_solution_deriv {w U f : ℝ → ℝ} {a m b c : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b) (hU : Antitone U)
    (hUb : ∀ x, U x ∈ Icc a b)
    (hfix : ∀ x, U x = relax c (convolution w (f ∘ U)) x) :
    ∀ x t, HasDerivAt (fun t => U (x - c * t))
      (-U (x - c * t) + ∫ y, w (x - y) * f (U (y - c * t))) t := by
  let G := convolution w (f ∘ U)
  have hfa := hf.contDiff.continuous.measurable.comp hU.measurable
  have hfb x := firing_norm_le hf (hUb x)
  obtain ⟨C, _, hC⟩ := convolution_hasDerivAt hw ((abs_nonneg a).trans (le_max_left _ _))
  obtain ⟨D, hDc, hD, hDb⟩ := hC hfa hfb
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  intro x t
  let y := x - c * t
  obtain ⟨d, hd, he⟩ :=
    relax_hasDerivAt hGc hDc hD (fixedPoint_convolution_bound hw hfa hfb) hDb c y
  rw [← funext hfix] at hd
  have hh := hd.comp t ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c))
  have hconv : (∫ z, w (x - z) * f (U (z - c * t))) = G y := by
    rw [← convolution_eq w (fun z => f (U (z - c * t))) x]
    unfold G y convolution
    congr 1 with z
    exact congrArg (fun s => w z * f (U s)) (sub_right_comm x z (c * t))
  have hcoeff : d * (0 - c * 1) = -U y + G y := by
    rw [hfix y]
    change d * (0 - c * 1) = -relax c G y + G y
    linarith only [he]
  rw [hcoeff] at hh
  rw [hconv]
  exact hh

private theorem limit_is_fixed {w f U : ℝ → ℝ} {a m b c q : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (hU : Antitone U) (hb : ∀ x, U x ∈ Icc a b)
    (hfix : ∀ x, U x = relax c (convolution w (f ∘ U)) x)
    {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    (hshift : ∀ t : ℝ, Tendsto (fun x => x + t) l l) (hq : Tendsto U l (𝓝 q)) :
    f q = q := by
  have hm := hf.contDiff.continuous.measurable.comp hU.measurable
  have hn x := firing_norm_le hf (hb x)
  have hG : Continuous (convolution w (f ∘ U)) := by
    rw [funext (convolution_eq w (f ∘ U))]
    exact convolution_continuous hw.integrable hm hn
  have hlim : Tendsto (f ∘ U) l (𝓝 (f q)) :=
    hf.contDiff.continuous.continuousAt.tendsto.comp hq
  have hconv := convolution_tendsto_const hw hm hn (fun y => hlim.comp (hshift (-y)))
  have hr : Tendsto (relax c (convolution w (f ∘ U))) l (𝓝 (f q)) :=
    relax_tendsto_const (c := fun _ => c) hG.measurable
      (fixedPoint_convolution_bound hw hm hn) id (fun t _ => hconv.comp (hshift (c * t)))
  exact tendsto_nhds_unique hr ((funext hfix) ▸ hq)

private theorem front_of_pinned_solution {w f U : ℝ → ℝ} {a m b c : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (hU : Antitone U) (hUc : Continuous U) (hb : ∀ x, U x ∈ Icc a b)
    (hpin : U 0 = m) (hnc : ¬ ∀ x, U x = m)
    (hfix : ∀ x, U x = relax c (convolution w (f ∘ U)) x) :
    IsTravellingFront w f a b c U := by
  let lo := ⨅ x, U x
  let hi := ⨆ x, U x
  obtain ⟨ht, hd⟩ := antitone_limits hU hb
  have hfront : IsTravellingFront w f lo hi c U :=
    ⟨hU, hd, ht, relax_solution_deriv hw hf hU hb hfix⟩
  have hmem := profile_mem_Icc hfront
  have hlt : lo < hi := by
    refine ((hmem 0).1.trans (hmem 0).2).lt_of_ne fun he => hnc fun x => ?_
    linarith [(hmem x).1, (hmem x).2, (hmem 0).1, (hmem 0).2]
  have hlo : lo ∈ Icc a b := isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall hb)
  have hhi : hi ∈ Icc a b := isClosed_Icc.mem_of_tendsto hd (Eventually.of_forall hb)
  have hfl := limit_is_fixed hw hf hU hb hfix
    (fun t => tendsto_atTop_add_const_right _ t tendsto_id) ht
  have hfh := limit_is_fixed hw hf hU hb hfix
    (fun t => tendsto_atBot_add_const_right _ t tendsto_id) hd
  -- A nonconstant profile cannot attain either limit at a finite point.
  have hm := profile_between_limits hw hf hfront hUc (Icc_subset_Icc hlo.1 hhi.2)
    hfl hfh hlt 0
  rw [hpin] at hm
  have hl : lo = a := by
    rcases hf.fixed_only lo hlo hfl with h | h | h
    · exact h
    · exact (hm.1.ne h).elim
    · exact ((hm.1.trans hf.lt₂₃).ne h).elim
  have hh : hi = b := by
    rcases hf.fixed_only hi hhi hfh with h | h | h
    · exact ((hf.lt₁₂.trans hm.2).ne' h).elim
    · exact (hm.2.ne' h).elim
    · exact h
  rw [hl, hh] at hfront
  exact hfront

private theorem exists_travellingFront {w f : ℝ → ℝ} {a m b : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f a m b) :
    ∃ c U, IsTravellingFront w f a b c U := by
  obtain ⟨k, hk⟩ := exists_between hf.lt₁₂
  obtain ⟨r, hr⟩ := exists_between hf.lt₂₃
  obtain ⟨C, hC, hCR, hCL⟩ := speed_bounds hw hf (k := k) (r := r) hk hr
  obtain ⟨L, hL⟩ := bounded_convolution_lipschitz hw
    ((abs_nonneg a).trans (le_max_left |a| |b|))
  -- Compactness gives simultaneous convergence of speeds and profiles.
  choose c hc U hU hpin hfix using fun n : ℕ =>
    finiteProfile hw hf hL hC (Nat.cast_nonneg n) hk hr hCR hCL
  have hmem (n : ℕ) : (c n, U n) ∈ Icc (-C) C ×ˢ profileSet a b L := ⟨hc n, hU n⟩
  obtain ⟨p, hp, φ, hφ, hs⟩ :=
    (isCompact_Icc.prod (profileSet_compact a b L)).tendsto_subseq hmem
  have hc' : Tendsto (fun n => c (φ n)) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hs
  have hV (x : ℝ) : Tendsto (fun n => U (φ n) x) atTop (𝓝 (p.2 x)) :=
    ((continuous_eval_const x).comp continuous_snd).continuousAt.tendsto.comp hs
  have hR : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  refine ⟨p.1, p.2, front_of_pinned_solution hw hf hp.2.2.1 p.2.continuous hp.2.1 ?_ ?_ ?_⟩
  · exact tendsto_nhds_unique (hV 0) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (hpin (φ n)).symm))
  · intro he
    apply no_constant_limit hw hf (fun n => Nat.cast_nonneg (φ n)) hR
      (fun n => hU (φ n)) (fun n => hpin (φ n)) (fun n => hfix (φ n))
    exact fun x => (he x) ▸ hV x
  · let E (n : ℕ) := extendProfile a b (φ n) (U (φ n))
    have hE (n : ℕ) := extendProfile_properties (R := (φ n : ℝ))
      (hU (φ n)).2.1 (hU (φ n)).1
    have hm (n : ℕ) : Measurable (f ∘ E n) :=
      hf.contDiff.continuous.measurable.comp (hE n).2.measurable
    have hb (n : ℕ) (x : ℝ) : ‖(f ∘ E n) x‖ ≤ max |a| |b| :=
      firing_norm_le hf ((hE n).1 x)
    -- At each fixed point of the line the extension eventually agrees with the profile.
    have ht (x : ℝ) : Tendsto (fun n => E n x) atTop (𝓝 (p.2 x)) := by
      apply (hV x).congr'
      filter_upwards [hR.eventually (eventually_ge_atTop |x|)] with n hn
      obtain ⟨hl, hu⟩ := abs_le.mp hn
      simp only [E, extendProfile, ite_eq_right (not_lt_of_ge hl),
        ite_eq_right (not_lt_of_ge hu)]
    have hg (x : ℝ) := convolution_tendsto (g := f ∘ p.2) (l := atTop) hw hm hb
      (Eventually.of_forall fun y => hf.contDiff.continuous.continuousAt.tendsto.comp (ht y)) x
    intro x
    have hrel := relax_tendsto hc' (fun n => hL (hm n) (hb n))
      (fun n => fixedPoint_convolution_bound hw (hm n) (hb n)) hg x
    exact tendsto_nhds_unique ((hV x).congr' (Eventually.of_forall fun n => hfix (φ n) x)) hrel

/-- **Existence and uniqueness of the bistable front** (Ermentrout and McLeod 1993). Let `w` be
nonnegative, bounded, even and integrable with `∫ w = 1`, and absolutely continuous with an
integrable derivative (`w x = w 0 + ∫_0^x w'`, `w'` integrable), and let `f` be `C¹` with `f' > 0`
on `[u₁, u₃]` and with exactly the fixed points `u₁ < u₂ < u₃` in `[u₁, u₃]`, where `f'(u₁) < 1` and
`f'(u₃) < 1`. Then there are a speed `c` and a profile `U` of a travelling front from `u₃` to `u₁`;
every travelling front from `u₃` to `u₁`, with speed `c'` and profile `U'`, has `c' = c` and
`U' = U(· + ξ)` for some `ξ`; and `c > 0 ↔ ∫_{u₁}^{u₃} (f(u) - u) du > 0` and
`c = 0 ↔ ∫_{u₁}^{u₃} (f(u) - u) du = 0`.

Source: G. B. Ermentrout and J. B. McLeod, "Existence and uniqueness of travelling waves for a
neural network", Proc. Roy. Soc. Edinburgh Sect. A 123 (1993) 461–478. -/
public theorem existsUnique_travellingFront {w f : ℝ → ℝ} {u₁ u₂ u₃ : ℝ}
    (hw : IsNeuralKernel w) (hf : IsBistable f u₁ u₂ u₃) :
    ∃ c : ℝ, ∃ U : ℝ → ℝ, IsTravellingFront w f u₁ u₃ c U ∧
      (∀ c' : ℝ, ∀ U' : ℝ → ℝ, IsTravellingFront w f u₁ u₃ c' U' →
        c' = c ∧ ∃ ξ : ℝ, ∀ x, U' x = U (x + ξ)) ∧
      (0 < c ↔ 0 < ∫ u in u₁..u₃, (f u - u)) ∧ (c = 0 ↔ ∫ u in u₁..u₃, (f u - u) = 0) := by
  obtain ⟨c, U, hU⟩ := exists_travellingFront hw hf
  exact ⟨c, U, hU, fun _ _ hV => travellingFront_unique hw hf hU hV,
    travellingFront_speed_sign hw hf hU⟩

end WantedExt.Biology.Neuroscience.NeuralFieldFrontWanted
