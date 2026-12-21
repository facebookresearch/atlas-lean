/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.MonotoneTrajectory
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The spiking zone of an adaptive integrate-and-fire neuron

We use the positive tail of `F(x) - b x + I₀` to describe the strict voltage threshold, including
the case of no root. The continuous-time results below only use the current bound on the time
interval in question. Inverse-time derivatives are relative to the voltages actually attained.
-/

@[expose] public section

open Set Filter Topology

namespace AdaptiveIAF

/-- The spiking zone for a nonlinearity `F`, coupling `b` and lower input level `I₀` comprises the
states `(v,w)` with `w ≤ b v` and `F(x) - b x + I₀ > 0` at **every** voltage `x ≥ v`.
For a continuous nonlinearity with positive tail this excludes the rightmost nullcline root itself.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, Definition 1 and the strict voltage inequality in the proof of Theorem 5(ii). -/
def InSpikingZone (F : ℝ → ℝ) (b I₀ v w : ℝ) : Prop :=
  w ≤ b * v ∧ ∀ x, v ≤ x → 0 < F x - b * x + I₀

/-- Suppose `F` is continuous and `F(x) - b x + I₀` is eventually positive at infinity.
Then `(v,w)` is in the spiking zone precisely when `w ≤ b v` and every real root of
`F(r) - b r + I₀ = 0` is strictly below `v`. With no roots the latter condition is vacuous.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, Definition 1 and Theorem 5(ii); the root-free formulation is derived here. -/
theorem inSpikingZone_iff_roots_lt {F : ℝ → ℝ} {b I₀ v w : ℝ} (hF : Continuous F)
    (hpos : ∀ᶠ x in atTop, 0 < F x - b * x + I₀) :
    InSpikingZone F b I₀ v w ↔ w ≤ b * v ∧ ∀ r, F r - b * r + I₀ = 0 → r < v := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h r hr
    by_contra! hvr
    exact (h r hvr).ne' hr
  · intro h x hx
    by_contra! hn
    obtain ⟨y, hxy, hy⟩ := ((eventually_ge_atTop x).and hpos).exists
    have hc : Continuous (fun z ↦ F z - b * z + I₀) := by fun_prop
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc hxy hc.continuousOn (show
      (0 : ℝ) ∈ Icc (F x - b * x + I₀) (F y - b * y + I₀) from ⟨hn, hy.le⟩)
    exact (not_lt_of_ge (hx.trans hz.1)) (h z he)

private theorem gap_nonneg {v w F I : ℝ → ℝ} {a b s t : ℝ} (hst : s ≤ t) (hb : 0 ≤ b)
    (h0 : w s ≤ b * v s) (hG : ∀ x ∈ Icc s t, 0 ≤ F (v x) - b * v x + I x)
    (hv : ∀ x ∈ Icc s t, HasDerivAt v (F (v x) - w x + I x) x)
    (hw : ∀ x ∈ Icc s t, HasDerivAt w (a * (b * v x - w x)) x) : w t ≤ b * v t := by
  let H (x : ℝ) := Real.exp ((a - b) * x) * (b * v x - w x)
  have hd (x : ℝ) (hx : x ∈ Icc s t) : HasDerivAt H
      (Real.exp ((a - b) * x) * (b * (F (v x) - b * v x + I x))) x := by
    have he := ((hasDerivAt_id x).const_mul (a - b)).exp
    exact (he.mul (((hv x hx).const_mul b).sub (hw x hx))).congr_deriv (by dsimp; ring)
  have hm : MonotoneOn H (Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    · exact fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hb (hG x (interior_subset hx)))
  have hHt := (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h0)).trans
    (hm (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp hHt)

/-- On `[s,t]` let `v' = F(v) - w + I` and `w' = a(bv - w)`. If `b ≥ 0`, `I ≥ I₀` throughout
this interval and the initial state belongs to the spiking zone, all its states stay in the zone,
voltage is strictly increasing, and its velocity is strictly positive. This needs no sign on `a`.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, Theorem 2(i,ii) and Appendix A, Theorem 5. -/
theorem spikingZone_invariant {v w F I : ℝ → ℝ} {a b I₀ s t : ℝ} (hb : 0 ≤ b)
    (h0 : InSpikingZone F b I₀ (v s) (w s)) (hI : ∀ x ∈ Icc s t, I₀ ≤ I x)
    (hv : ∀ x ∈ Icc s t, HasDerivAt v (F (v x) - w x + I x) x)
    (hw : ∀ x ∈ Icc s t, HasDerivAt w (a * (b * v x - w x)) x) :
    (∀ x ∈ Icc s t, InSpikingZone F b I₀ (v x) (w x) ∧ 0 < F (v x) - w x + I x) ∧
      StrictMonoOn v (Icc s t) := by
  have hc : ContinuousOn v (Icc s t) := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  let S := {x | v s ≤ v x}
  have hclosed : IsClosed (S ∩ Icc s t) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hgap (x : ℝ) (hx : x ∈ Icc s t) (hall : Icc s x ⊆ S) : w x ≤ b * v x := by
    have hs : Icc s x ⊆ Icc s t := Icc_subset_Icc_right hx.2
    refine gap_nonneg hx.1 hb h0.1 (fun z hz ↦ ?_) (fun z hz ↦ hv z (hs hz))
      (fun z hz ↦ hw z (hs hz))
    linarith [h0.2 (v z) (hall hz), hI z (hs hz)]
  have hS : Icc s t ⊆ S := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (show s ∈ S by simp [S])
    intro x hx hall
    have hstart : v s ≤ v x := hall (right_mem_Icc.mpr hx.1)
    have hx' := Ico_subset_Icc_self hx
    have hp : 0 < F (v x) - w x + I x := by
      linarith [hgap x hx' hall, h0.2 (v x) hstart, hI x hx']
    exact (MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_pos (hv x hx') hp).1.mono
      fun y hy ↦ hstart.trans hy.le
  have hzone (x : ℝ) (hx : x ∈ Icc s t) : InSpikingZone F b I₀ (v x) (w x) ∧
      0 < F (v x) - w x + I x := by
    have hle := hgap x hx ((Icc_subset_Icc_right hx.2).trans hS)
    exact ⟨⟨hle, fun y hy ↦ h0.2 y ((hS hx).trans hy)⟩,
      by linarith [h0.2 (v x) (hS hx), hI x hx]⟩
  exact ⟨hzone, strictMonoOn_of_deriv_pos (convex_Icc s t) hc fun x hx ↦ by
    rw [(hv x (interior_subset hx)).deriv]; exact (hzone x (interior_subset hx)).2⟩

/-- Under the same interval ODEs, initial spiking-zone condition, `b ≥ 0` and current lower bound
`I ≥ I₀` on `[s,t]`, let `T` invert `v` on that interval. At each attained voltage `v x`, the
derivatives of `T` and `w ∘ T` within the voltage image are `1/(F(v x)-w x+I x)` and
`a(b v x-w x)/(F(v x)-w x+I x)`. The interval need not contain a spike.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, §3, equation (6), Theorem 2(ii). -/
theorem voltage_derivatives {v w F I : ℝ → ℝ} {a b I₀ s t x : ℝ} (hb : 0 ≤ b)
    (h0 : InSpikingZone F b I₀ (v s) (w s)) (hI : ∀ u ∈ Icc s t, I₀ ≤ I u)
    (hv : ∀ u ∈ Icc s t, HasDerivAt v (F (v u) - w u + I u) u)
    (hw : ∀ u ∈ Icc s t, HasDerivAt w (a * (b * v u - w u)) u) (hx : x ∈ Icc s t) :
    let T := Function.invFunOn v (Icc s t)
    let J := v '' Icc s t
    HasDerivWithinAt T (1 / (F (v x) - w x + I x)) J (v x) ∧
      HasDerivWithinAt (w ∘ T) (a * (b * v x - w x) / (F (v x) - w x + I x)) J (v x) := by
  have h := spikingZone_invariant hb h0 hI hv hw
  exact MathlibExt.Analysis.ODE.hasDerivWithinAt_reparametrize hx
    (fun u hu ↦ (hv u hu).continuousAt.continuousWithinAt) h.2
    (hv x hx).hasDerivWithinAt (hw x hx).hasDerivWithinAt (h.1 x hx).2.ne'

/-- Suppose `F` is continuous, `b ≥ 0`, `s ≤ t` and the initial state is in the strict spiking
zone at input `I₀`. On `[s,t]`, let the current stay above `I₀` and let `v,w` solve the voltage
and adaptation ODEs. If eventually `F(z) ≥ α z^p` with `α > 0` and `p > 1`, elapsed
time is bounded by the finite integral of `1/(F(z)-bz+I₀)` over `(v s,∞)`. The bound applies to
this interval; it does not predict a spike after the lower bound on the current ceases to hold.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, Appendix A, Theorem 5(ii); the explicit integral bound is derived here. -/
theorem spikingZone_elapsed_le {v w F I : ℝ → ℝ} {a b I₀ s t : ℝ} (hst : s ≤ t)
    (hF : Continuous F) (hb : 0 ≤ b) (h0 : InSpikingZone F b I₀ (v s) (w s))
    (hI : ∀ x ∈ Icc s t, I₀ ≤ I x)
    (hv : ∀ x ∈ Icc s t, HasDerivAt v (F (v x) - w x + I x) x)
    (hw : ∀ x ∈ Icc s t, HasDerivAt w (a * (b * v x - w x)) x)
    {α p : ℝ} (hα : 0 < α) (hp : 1 < p) (hg : ∀ᶠ z in atTop, α * z ^ p ≤ F z) :
    t - s ≤ ∫ z in Ioi (v s), (F z - b * z + I₀)⁻¹ := by
  have hInt := MathlibExt.Analysis.ODE.integrableOn_pow_div_affinePerturbation 0 hF h0.2 hα
    (by simpa using hp) hg
  have hi : MeasureTheory.IntegrableOn (fun z ↦ (F z - b * z + I₀)⁻¹) (Ioi (v s)) := by
    simpa only [pow_zero, one_div] using hInt.mono_set Ioi_subset_Ici_self
  obtain ⟨hz, hm⟩ := spikingZone_invariant hb h0 hI hv hw
  exact MathlibExt.Analysis.ODE.elapsed_le_integral_inv_speed hst (by fun_prop) h0.2 hi
    (fun x hx ↦ hm.monotoneOn (left_mem_Icc.mpr hst) hx hx.1) hv
    (fun x hx ↦ by linarith [(hz x hx).1.1, hI x hx])

/-- Let an inverse time `T` be continuous on the full voltage ray `[c,∞)` and satisfy
`T'(x) = 1/(F(x)-W(x)+I(T(x)))` for `x > c`. Assume `F` continuous, `F(x)-bx+I₀ > 0` for
`x ≥ c`, `W(x) ≤ bx` and `I(T(x)) ≥ I₀` for `x > c`. If eventually `F(x) ≥ α x^p` with
`α > 0` and `p > 1`, `T` has a finite limit at infinity.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, Theorems 2(ii) and 5(ii), equation (6). -/
theorem spikeTime_limit {T W F I : ℝ → ℝ} {c b I₀ α p : ℝ} (hF : Continuous F)
    (hG : ∀ x, c ≤ x → 0 < F x - b * x + I₀) (hw : ∀ x, c < x → W x ≤ b * x)
    (hI : ∀ x, c < x → I₀ ≤ I (T x)) (hc : ContinuousOn T (Ici c))
    (hd : ∀ x, c < x → HasDerivAt T (1 / (F x - W x + I (T x))) x)
    (hα : 0 < α) (hp : 1 < p) (hg : ∀ᶠ x in atTop, α * x ^ p ≤ F x) :
    ∃ L : ℝ, Tendsto T atTop (𝓝 L) := by
  have hi := MathlibExt.Analysis.ODE.integrableOn_pow_div_affinePerturbation 0 hF hG hα
    (by simpa using hp) hg
  have hk : MeasureTheory.IntegrableOn (fun x ↦ (F x - b * x + I₀)⁻¹) (Ici c) := by
    simpa only [pow_zero, one_div] using hi
  obtain ⟨L, hL, _⟩ := MathlibExt.Analysis.ODE.exists_tendsto_of_deriv_le_integrable hc hd
    (k := fun x ↦ (F x - b * x + I₀)⁻¹) (fun x hx ↦ by
      have hle : F x - b * x + I₀ ≤ F x - W x + I (T x) := by linarith [hw x hx, hI x hx]
      rw [one_div]
      exact ⟨inv_nonneg.mpr ((hG x hx.le).le.trans hle), inv_anti₀ (hG x hx.le) hle⟩) hk
  exact ⟨L, hL⟩

/-- Let adaptation `W` be continuous on the full voltage ray `[c,∞)` and satisfy
`W'(x) = a(bx-W(x))/(F(x)-W(x)+I(T(x)))` for `x > c`. Suppose `a ≥ 0`, `F` continuous,
`F(x)-bx+I₀ > 0` for `x ≥ c`, and `W(x) ≤ bx`, `I(T(x)) ≥ I₀` for `x > c`. If eventually
`F(x) ≥ α x^p` with `α > 0` and `p > 2`, the adaptation has a finite limit at infinite voltage.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, assumption (A2), §3, equation (6); derivative comparison derived here. -/
theorem adaptation_limit {T W F I : ℝ → ℝ} {c a b I₀ α p : ℝ} (ha : 0 ≤ a) (hF : Continuous F)
    (hG : ∀ x, c ≤ x → 0 < F x - b * x + I₀) (hw : ∀ x, c < x → W x ≤ b * x)
    (hI : ∀ x, c < x → I₀ ≤ I (T x)) (hc : ContinuousOn W (Ici c))
    (hd : ∀ x, c < x → HasDerivAt W (a * (b * x - W x) / (F x - W x + I (T x))) x)
    (hα : 0 < α) (hp : 2 < p) (hg : ∀ᶠ x in atTop, α * x ^ p ≤ F x) :
    ∃ L : ℝ, Tendsto W atTop (𝓝 L) := by
  let q (x : ℝ) := F x - b * x + I₀
  have hden (x : ℝ) (hx : c < x) : q x ≤ F x - W x + I (T x) := by
    dsimp [q]; linarith [hw x hx, hI x hx]
  have hn (x : ℝ) (hx : c < x) := mul_nonneg ha (sub_nonneg.mpr (hw x hx))
  have hpos (x : ℝ) (hx : c < x) := div_nonneg (hn x hx) ((hG x hx.le).le.trans (hden x hx))
  have hm : MonotoneOn W (Ici c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici c) hc
    · rw [interior_Ici]; exact fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro x hx; rw [(hd x hx).deriv]; exact hpos x hx
  have h0 := MathlibExt.Analysis.ODE.integrableOn_pow_div_affinePerturbation 0 hF hG hα
    (by norm_num; linarith) hg
  have h1 := MathlibExt.Analysis.ODE.integrableOn_pow_div_affinePerturbation 1 hF hG hα
    (by norm_num; exact hp) hg
  have hk : MeasureTheory.IntegrableOn (fun x ↦ a * b * (x / q x) - a * W c * (1 / q x))
      (Ici c) := by
    simpa only [MeasureTheory.IntegrableOn, Pi.sub_def, q, pow_zero, pow_one] using
      (h1.const_mul (a * b)).sub (h0.const_mul (a * W c))
  obtain ⟨L, hL, _⟩ := MathlibExt.Analysis.ODE.exists_tendsto_of_deriv_le_integrable hc hd
    (k := fun x ↦ a * b * (x / q x) - a * W c * (1 / q x)) (fun x hx ↦ ⟨hpos x hx, by
      calc
        _ ≤ a * (b * x - W x) / q x := div_le_div_of_nonneg_left (hn x hx) (hG x hx.le) (hden x hx)
        _ ≤ a * (b * x - W c) / q x := by
          apply div_le_div_of_nonneg_right _ (hG x hx.le).le
          exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hm le_rfl hx.le hx.le) _) ha
        _ = _ := by ring⟩) hk
  exact ⟨L, hL⟩

/-- In the quadratic model let `a,b > 0` and let `W` be continuous on the full voltage ray
`[c,∞)` with `W'(x) = a(bx-W(x))/(x²-W(x)+I(T(x)))` for `x > c`. Suppose `W(x) ≤ bx`, the
voltage speed `x²-W(x)+I(T(x))` is positive, and the current `I(T(x))` is bounded above by `J`
for all `x > c`. Then `W` tends to positive infinity with voltage.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, §1 (quadratic model) and equation (6);
the logarithmic comparison is derived here. -/
theorem quadratic_adaptation_tendsto_atTop {T W I : ℝ → ℝ} {a b c J : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : ContinuousOn W (Ici c)) (hw : ∀ x, c < x → W x ≤ b * x)
    (hD : ∀ x, c < x → 0 < x ^ 2 - W x + I (T x)) (hJ : ∀ x, c < x → I (T x) ≤ J)
    (hd : ∀ x, c < x → HasDerivAt W (a * (b * x - W x) / (x ^ 2 - W x + I (T x))) x) :
    Tendsto W atTop atTop := by
  have hm : MonotoneOn W (Ici c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici c) hc
    · rw [interior_Ici]; exact fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro x hx; rw [(hd x hx).deriv]
      exact div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr (hw x hx))) (hD x hx).le
  apply tendsto_atTop_atTop.mpr
  intro M
  by_contra! h
  have hMW (x : ℝ) (hx : c ≤ x) : W x ≤ M := by
    obtain ⟨y, hy, hyM⟩ := h x
    exact (hm hx (hx.trans hy) hy).trans hyM.le
  let K := a * b / 4
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨R, hR⟩ := eventually_atTop.mp (((eventually_gt_atTop c).and
    (eventually_ge_atTop (1 : ℝ))).and ((eventually_ge_atTop (J - W c)).and
      (eventually_ge_atTop (2 * M / b))))
  let U (x : ℝ) := W x - K * Real.log x
  have hu (x : ℝ) (hx : R ≤ x) : HasDerivAt U
      (a * (b * x - W x) / (x ^ 2 - W x + I (T x)) - K * x⁻¹) x := by
    obtain ⟨⟨hxc, hx1⟩, _⟩ := hR x hx
    exact (hd x hxc).sub ((Real.hasDerivAt_log (by linarith : x ≠ 0)).const_mul K)
  have monoU : MonotoneOn U (Ici R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici R)
      (fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt)
    · exact fun x hx ↦ (hu x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxR : R ≤ x := interior_subset hx
      obtain ⟨⟨hxc, hx1⟩, hshift, hMx⟩ := hR x hxR
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      rw [(hu x hxR).deriv, sub_nonneg, ← div_eq_mul_inv, div_le_div_iff₀ hx0 (hD x hxc)]
      have htop : x ^ 2 - W x + I (T x) ≤ 2 * x ^ 2 := by
        nlinarith [hm le_rfl hxc.le hxc.le, hJ x hxc, mul_nonneg (sub_nonneg.mpr hx1) hx0.le]
      have hlow : b * x / 2 ≤ b * x - W x := by
        nlinarith [hMW x hxc.le, (div_le_iff₀ hb).mp hMx]
      have h1 := mul_le_mul_of_nonneg_left htop hK.le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow ha.le) hx0.le
      dsimp [K] at h1 ⊢
      linarith only [h1, h2]
  obtain ⟨x, hx, hxlog⟩ := ((eventually_ge_atTop R).and
    (Real.tendsto_log_atTop.eventually_gt_atTop ((M - W R) / K + Real.log R))).exists
  have hj := monoU le_rfl hx hx
  dsimp [U] at hj
  have hh : (M - W R) / K < Real.log x - Real.log R := by linarith only [hxlog]
  nlinarith only [hj, (div_lt_iff₀ hK).mp hh, hMW x (hR x hx).1.1.le]

/-- Let `F` be continuously differentiable with `F(x) ≥ α x^p` eventually, for some `α > 0`
and `p > 1`. Assume `a,b ≥ 0`, `I` is continuous on the real line, and `I(t) ≥ I₀` for every
`t ≥ s`. Starting at `(v₀,w₀)` in the strict spiking zone at `s`, there is a real time `B > s`
and a solution of the two model ODEs on `[s,B)` with these initial values, for which the voltage
tends to positive infinity as `t` tends to `B` from the left.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, Appendix A, Theorem 5(ii); the lower bound here persists until explosion. -/
theorem exists_finite_spike {F I : ℝ → ℝ} {a b I₀ s v₀ w₀ α p : ℝ} (hF : ContDiff ℝ 1 F)
    (hi : Continuous I) (ha : 0 ≤ a) (hb : 0 ≤ b) (hI : ∀ t, s ≤ t → I₀ ≤ I t)
    (h0 : InSpikingZone F b I₀ v₀ w₀) (hα : 0 < α) (hp : 1 < p)
    (hg : ∀ᶠ z in atTop, α * z ^ p ≤ F z) :
    ∃ B > s, ∃ v w : ℝ → ℝ, v s = v₀ ∧ w s = w₀ ∧
      (∀ t ∈ Ico s B, HasDerivAt v (F (v t) - w t + I t) t ∧
        HasDerivAt w (a * (b * v t - w t)) t) ∧ Tendsto v (𝓝[<] B) atTop := by
  let H (y : ℝ × ℝ) : ℝ × ℝ := (F y.1 - y.2, a * (b * y.1 - y.2))
  let f (z : ℝ × (ℝ × ℝ)) := H z.2 + (I z.1, 0)
  have hH : ContDiff ℝ 1 H := by dsimp [H]; fun_prop
  have hf : Continuous f := by dsimp [f]; fun_prop (disch := exact hH.continuous)
  obtain ⟨J, X, hinit, hJ, hsJ, hseg, hX, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      univ f s (v₀, w₀) isOpen_univ (mem_univ _) hf.continuousOn (by
        intro z _
        obtain ⟨C, U, hU, hL⟩ := hH.locallyLipschitz z.2
        refine ⟨C, Prod.snd ⁻¹' U, continuous_snd.continuousAt hU, ?_⟩
        intro t x y hx hy
        simpa only [f, dist_add_right] using hL.dist_le_mul x hx.1 y hy.1)
  let v (t : ℝ) := (X t).1
  let w (t : ℝ) := (X t).2
  have hvs : v s = v₀ := congrArg Prod.fst hinit
  have hws : w s = w₀ := congrArg Prod.snd hinit
  have hstart : InSpikingZone F b I₀ (v s) (w s) := by rwa [hvs, hws]
  have hv (t : ℝ) (ht : t ∈ J) : HasDerivAt v (F (v t) - w t + I t) t := by
    simpa [v, w, f, H] using (hX t ht).2.hasFDerivAt.fst.hasDerivAt
  have hw (t : ℝ) (ht : t ∈ J) : HasDerivAt w (a * (b * v t - w t)) t := by
    simpa [v, w, f, H] using (hX t ht).2.hasFDerivAt.snd.hasDerivAt
  let A := ∫ z in Ioi (v s), (F z - b * z + I₀)⁻¹
  have hbdd : BddAbove J := by
    refine ⟨max s (s + A), fun t ht ↦ ?_⟩
    rcases le_total t s with h | h
    · exact h.trans (le_max_left ..)
    have hsub := hseg s hsJ t ht
    have hlen : t - s ≤ A := spikingZone_elapsed_le h hF.continuous hb hstart
      (fun y hy ↦ hI y hy.1) (fun y hy ↦ hv y (hsub hy)) (fun y hy ↦ hw y (hsub hy)) hα hp hg
    exact (show t ≤ s + A by linarith only [hlen]).trans (le_max_right ..)
  let B := sSup J
  have hlt (t : ℝ) (ht : t ∈ J) : t < B := by
    have hnear : ∀ᶠ y in 𝓝[>] t, y ∈ J := nhdsWithin_le_nhds (hJ.mem_nhds ht)
    have hright : ∀ᶠ y in 𝓝[>] t, t < y := self_mem_nhdsWithin
    obtain ⟨y, hyJ, hty⟩ := (hnear.and hright).exists
    exact lt_of_lt_of_le hty (le_csSup hbdd hyJ)
  have hsubJ (t : ℝ) (ht : t ∈ Ico s B) : t ∈ J := by
    obtain ⟨r, hr, htr⟩ := (lt_csSup_iff hbdd ⟨s, hsJ⟩).mp ht.2
    exact hseg s hsJ r hr ⟨ht.1, htr.le⟩
  refine ⟨B, hlt s hsJ, v, w, hvs, hws, fun t ht ↦ ⟨hv t (hsubJ t ht), hw t (hsubJ t ht)⟩,
    tendsto_atTop.mpr fun M ↦ ?_⟩
  let K := Icc s B ×ˢ (Icc (v s) M ×ˢ Icc (w s) (b * M))
  obtain ⟨r, hr, hex⟩ := (hexit K (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    (subset_univ _)).1
  filter_upwards [Ioo_mem_nhdsLT (hlt s hsJ), Ioo_mem_nhdsLT (hlt r hr)] with t ht hrt
  have htJ := hsubJ t ⟨ht.1.le, ht.2⟩
  have hsub := hseg s hsJ t htJ
  obtain ⟨hz, hm⟩ := spikingZone_invariant hb hstart (fun y hy ↦ hI y hy.1)
    (fun y hy ↦ hv y (hsub hy)) (fun y hy ↦ hw y (hsub hy))
  have hwm : MonotoneOn w (Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun y hy ↦ (hw y (hsub hy)).continuousAt.continuousWithinAt)
    · exact fun y hy ↦ (hw y (hsub (interior_subset hy))).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hw y (hsub (interior_subset hy))).deriv]
      exact mul_nonneg ha (sub_nonneg.mpr (hz y (interior_subset hy)).1.1)
  have hl := left_mem_Icc.mpr ht.1.le
  have hr' := right_mem_Icc.mpr ht.1.le
  by_contra! hM
  exact hex t htJ hrt.1.le ⟨⟨ht.1.le, ht.2.le⟩,
    ⟨hm.monotoneOn hl hr' ht.1.le, hM.le⟩, hwm hl hr' ht.1.le,
    (hz t hr').1.1.trans (mul_le_mul_of_nonneg_left hM.le hb)⟩

/-- Let `s < B` and let `v,w` solve the model ODEs on `[s,B)`, with initial state in the strict
spiking zone, `b ≥ 0`, and `I ≥ I₀` on that interval. If `v` tends to positive infinity at `B`
from the left, all voltages from `v(s)` onwards are attained. The inverse `T` on `[s,B)` sends
positive infinity exactly to the left-neighborhood filter at `B`. At every voltage `z > v(s)`,
`T` and `W = w ∘ T` satisfy equation (6), with the current evaluated at `T(z)`.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, §3, equation (6), Theorem 2(ii). -/
theorem coordinates_at_spike {v w F I : ℝ → ℝ} {a b I₀ s B : ℝ} (hs : s < B) (hb : 0 ≤ b)
    (h0 : InSpikingZone F b I₀ (v s) (w s)) (hI : ∀ x ∈ Ico s B, I₀ ≤ I x)
    (hv : ∀ x ∈ Ico s B, HasDerivAt v (F (v x) - w x + I x) x)
    (hw : ∀ x ∈ Ico s B, HasDerivAt w (a * (b * v x - w x)) x) (hl : Tendsto v (𝓝[<] B) atTop) :
    let T := Function.invFunOn v (Ico s B)
    let W := w ∘ T
    v '' Ico s B = Ici (v s) ∧ Filter.map T atTop = 𝓝[<] B ∧ ∀ z, v s < z →
      HasDerivAt T (1 / (F z - W z + I (T z))) z ∧
      HasDerivAt W (a * (b * z - W z) / (F z - W z + I (T z))) z := by
  let S := Ico s B
  have hc : ContinuousOn v S := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hinterval (r : ℝ) (hr : r ∈ S) := spikingZone_invariant (s := s) (t := r) hb h0
    (fun x hx ↦ hI x ⟨hx.1, hx.2.trans_lt hr.2⟩) (fun x hx ↦ hv x ⟨hx.1, hx.2.trans_lt hr.2⟩)
    (fun x hx ↦ hw x ⟨hx.1, hx.2.trans_lt hr.2⟩)
  have hm : StrictMonoOn v S := fun x hx y hy hxy ↦
    (hinterval y hy).2 ⟨hx.1, hxy.le⟩ ⟨hy.1, le_rfl⟩ hxy
  obtain ⟨himage, hmap⟩ := MathlibExt.Analysis.ODE.image_and_map_invFunOn_of_blowup hs hc hm hl
  refine ⟨himage, hmap, fun z hz ↦ ?_⟩
  have hz' : z ∈ v '' S := by rw [himage]; exact hz.le
  obtain ⟨t, ht, rfl⟩ := hz'
  have hpos := ((hinterval t ht).1 t (right_mem_Icc.mpr ht.1)).2
  obtain ⟨hT, hW⟩ := MathlibExt.Analysis.ODE.hasDerivWithinAt_reparametrize ht hc hm
    (hv t ht).hasDerivWithinAt (hw t ht).hasDerivWithinAt hpos.ne'
  have hn : v '' S ∈ 𝓝 (v t) := by rw [himage]; exact Ici_mem_nhds hz
  have hback : Function.invFunOn v (Ico s B) (v t) = t := hm.injOn.leftInvOn_invFunOn ht
  simpa only [S, Function.comp_apply, hback] using
    And.intro (hT.hasDerivAt hn) (hW.hasDerivAt hn)

private theorem adaptation_on_voltage_image {v w F I : ℝ → ℝ} {a b I₀ s B : ℝ} (hs : s < B)
    (hb : 0 ≤ b) (h0 : InSpikingZone F b I₀ (v s) (w s)) (hI : ∀ x ∈ Ico s B, I₀ ≤ I x)
    (hv : ∀ x ∈ Ico s B, HasDerivAt v (F (v x) - w x + I x) x)
    (hw : ∀ x ∈ Ico s B, HasDerivAt w (a * (b * v x - w x)) x) (hl : Tendsto v (𝓝[<] B) atTop) :
    let T := Function.invFunOn v (Ico s B)
    let W := w ∘ T
    Filter.map T atTop = 𝓝[<] B ∧ ∀ z, v s < z → T z ∈ Ico s B ∧ W z ≤ b * z ∧
      0 < F z - W z + I (T z) ∧
      HasDerivAt W (a * (b * z - W z) / (F z - W z + I (T z))) z := by
  obtain ⟨himage, hmap, hd⟩ := coordinates_at_spike hs hb h0 hI hv hw hl
  refine ⟨hmap, fun z hz ↦ ?_⟩
  let T := Function.invFunOn v (Ico s B)
  have hz' : z ∈ v '' Ico s B := by rw [himage]; exact hz.le
  obtain ⟨ht, he⟩ : T z ∈ Ico s B ∧ v (T z) = z := Function.invFunOn_pos hz'
  have hsub : Icc s (T z) ⊆ Ico s B := fun x hx ↦ ⟨hx.1, hx.2.trans_lt ht.2⟩
  have hzone := (spikingZone_invariant hb h0 (fun x hx ↦ hI x (hsub hx))
    (fun x hx ↦ hv x (hsub hx)) (fun x hx ↦ hw x (hsub hx))).1 (T z) (right_mem_Icc.mpr ht.1)
  refine ⟨ht, ?_, ?_, (hd z hz).2⟩
  · change w (T z) ≤ b * z
    simpa only [he] using hzone.1.1
  · change 0 < F z - w (T z) + I (T z)
    simpa only [he] using hzone.2

/-- Let `s < B`, `a,b ≥ 0`, and let `v,w` satisfy the voltage and adaptation ODEs on `[s,B)`
with initial state in the strict spiking zone and `I(t) ≥ I₀` throughout. Suppose `v(t)` tends
to positive infinity as `t` tends to `B` from below. If `F` is continuous and eventually
`F(x) ≥ α x^p` for some `α > 0` and `p > 2`, then `w(t)` has a finite left limit at `B`.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, assumption (A2) and Theorem 2(ii). -/
theorem adaptation_limit_at_spike {v w F I : ℝ → ℝ} {s B a b I₀ α p : ℝ} (hs : s < B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : InSpikingZone F b I₀ (v s) (w s))
    (hI : ∀ t ∈ Ico s B, I₀ ≤ I t) (hv : ∀ t ∈ Ico s B, HasDerivAt v (F (v t) - w t + I t) t)
    (hw : ∀ t ∈ Ico s B, HasDerivAt w (a * (b * v t - w t)) t) (hl : Tendsto v (𝓝[<] B) atTop)
    (hF : Continuous F) (hα : 0 < α) (hp : 2 < p) (hg : ∀ᶠ x in atTop, α * x ^ p ≤ F x) :
    ∃ L : ℝ, Tendsto w (𝓝[<] B) (𝓝 L) := by
  let T := Function.invFunOn v (Ico s B)
  obtain ⟨hmap, h⟩ := adaptation_on_voltage_image hs hb h0 hI hv hw hl
  -- Start strictly inside the voltage image so ordinary derivatives also give endpoint continuity.
  let c := v s + 1
  have hsc : v s < c := lt_add_one _
  obtain ⟨L, hL⟩ := adaptation_limit (T := T) (W := w ∘ T) (c := c) ha hF
    (fun x hx ↦ h0.2 x (hsc.le.trans hx)) (fun x hx ↦ (h x (hsc.trans hx)).2.1)
    (fun x hx ↦ hI _ (h x (hsc.trans hx)).1)
    (fun x hx ↦ (h x (hsc.trans_le hx)).2.2.2.continuousAt.continuousWithinAt)
    (fun x hx ↦ (h x (hsc.trans hx)).2.2.2) hα hp hg
  refine ⟨L, ?_⟩
  rw [← hmap]
  exact tendsto_map'_iff.mpr hL

/-- Let `s < B` and `a,b > 0`. Suppose the quadratic model `F(x) = x²` starts in its strict
spiking zone, `I₀ ≤ I(t) ≤ J` on `[s,B)`, and `v,w` satisfy the two model ODEs there. If
`v(t)` tends to positive infinity as `t` tends to `B` from below, so does `w(t)`.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, §1 (quadratic model) and Theorem 2(ii). -/
theorem quadratic_adaptation_tendsto_at_spike {v w I : ℝ → ℝ} {s B a b I₀ J : ℝ} (hs : s < B)
    (ha : 0 < a) (hb : 0 < b) (h0 : InSpikingZone (fun x ↦ x ^ 2) b I₀ (v s) (w s))
    (hI : ∀ t ∈ Ico s B, I₀ ≤ I t) (hJ : ∀ t ∈ Ico s B, I t ≤ J)
    (hv : ∀ t ∈ Ico s B, HasDerivAt v (v t ^ 2 - w t + I t) t)
    (hw : ∀ t ∈ Ico s B, HasDerivAt w (a * (b * v t - w t)) t) (hl : Tendsto v (𝓝[<] B) atTop) :
    Tendsto w (𝓝[<] B) atTop := by
  let T := Function.invFunOn v (Ico s B)
  obtain ⟨hmap, h⟩ := adaptation_on_voltage_image hs hb.le h0 hI hv hw hl
  let c := v s + 1
  have hsc : v s < c := lt_add_one _
  have hW := quadratic_adaptation_tendsto_atTop (T := T) (W := w ∘ T) (c := c) ha hb
    (fun x hx ↦ (h x (hsc.trans_le hx)).2.2.2.continuousAt.continuousWithinAt)
    (fun x hx ↦ (h x (hsc.trans hx)).2.1) (fun x hx ↦ (h x (hsc.trans hx)).2.2.1)
    (fun x hx ↦ hJ _ (h x (hsc.trans hx)).1) (fun x hx ↦ (h x (hsc.trans hx)).2.2.2)
  rw [← hmap]
  exact tendsto_map'_iff.mpr hW

private theorem euler_step {F : ℝ → ℝ} {a b I₀ i h v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 < h) (hha : h * a ≤ 1) (hi : I₀ ≤ i) (hz : InSpikingZone F b I₀ v w) :
    let V := v + h * (F v - w + i)
    let W := w + h * a * (b * v - w)
    InSpikingZone F b I₀ V W ∧ v < V ∧ w ≤ W ∧
      (0 < a → w < b * v → w < W) ∧ (0 < b → W < b * V) := by
  dsimp only
  have hd : 0 < F v - w + i := by linarith [hz.2 v le_rfl, hz.1]
  have hV := mul_pos hh hd
  have hW := mul_nonneg (mul_nonneg hh.le ha) (sub_nonneg.mpr hz.1)
  have hrest := mul_nonneg (sub_nonneg.mpr hha) (sub_nonneg.mpr hz.1)
  have hgap := add_nonneg (mul_nonneg hb hV.le) hrest
  refine ⟨⟨by linarith only [hgap], fun y hy ↦ hz.2 y (by linarith only [hy, hV])⟩,
    by linarith only [hV], by linarith only [hW], ?_, ?_⟩
  · intro ha' hw
    exact lt_add_of_pos_right _ (mul_pos (mul_pos hh ha') (sub_pos.mpr hw))
  · intro hb'
    linarith only [add_pos_of_pos_of_nonneg (mul_pos hb' hV) hrest]

/-- Suppose `F` is continuous, `a,b ≥ 0`, the step is `h > 0` with `h a ≤ 1`, and every sampled
current `i n` is at least `I₀`. For the explicit Euler recurrence from an initial spiking-zone
state, all iterates stay in the zone, voltage increases strictly to infinity and adaptation is
nondecreasing. Adaptation increases strictly at a step when `a > 0` and `w n < b v n`;
if `b > 0` the latter strict inequality holds after the first step. This also covers `h a = 1`.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, equation (2) and Lemma 1; the boundary cases are derived here. -/
theorem euler_spikingZone {F : ℝ → ℝ} {i v w : ℕ → ℝ} {a b I₀ h : ℝ} (hF : Continuous F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) (hha : h * a ≤ 1)
    (hI : ∀ n, I₀ ≤ i n) (h0 : InSpikingZone F b I₀ (v 0) (w 0))
    (hv : ∀ n, v (n + 1) = v n + h * (F (v n) - w n + i n))
    (hw : ∀ n, w (n + 1) = w n + h * a * (b * v n - w n)) :
    (∀ n, InSpikingZone F b I₀ (v n) (w n)) ∧ StrictMono v ∧ Monotone w ∧
      (∀ n, 0 < a → w n < b * v n → w n < w (n + 1)) ∧
      (∀ n, 0 < b → w (n + 1) < b * v (n + 1)) ∧ Tendsto v atTop atTop := by
  have hz (n : ℕ) : InSpikingZone F b I₀ (v n) (w n) := by
    induction n with
    | zero => exact h0
    | succ n ih => rw [hv, hw]; exact (euler_step ha hb hh hha (hI n) ih).1
  have step (n : ℕ) := (euler_step ha hb hh hha (hI n) (hz n)).2
  have hvm : StrictMono v := strictMono_nat_of_lt_succ fun n ↦ by rw [hv]; exact (step n).1
  refine ⟨hz, hvm, monotone_nat_of_le_succ (fun n ↦ by rw [hw]; exact (step n).2.1),
    fun n ↦ by rw [hw]; exact (step n).2.2.1,
    fun n ↦ by rw [hw, hv]; exact (step n).2.2.2, hvm.monotone.tendsto_atTop_atTop_iff.mpr ?_⟩
  intro M
  by_contra! hM
  let G (x : ℝ) := F x - b * x + I₀
  have hc : Continuous G := by dsimp [G]; fun_prop
  obtain ⟨z, hzM, hzmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hM 0).le)
    hc.continuousOn
  have hp : 0 < h * G z := mul_pos hh (h0.2 z hzM.1)
  have hinc (n : ℕ) : h * G z ≤ v (n + 1) - v n := by
    have hm : G z ≤ G (v n) := hzmin ⟨hvm.monotone (Nat.zero_le n), (hM n).le⟩
    have hle : G z ≤ F (v n) - w n + i n := by dsimp [G] at hm; linarith [(hz n).1, hI n]
    rw [hv, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left hle hh.le
  have hlin (n : ℕ) : v 0 + n * (h * G z) ≤ v n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; linarith [hinc n]
  obtain ⟨n, hn⟩ := exists_lt_nsmul hp (M - v 0)
  rw [nsmul_eq_mul] at hn
  linarith [hlin n, hM n]

end AdaptiveIAF
