/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AMR22Problem2070.ConformalSewing
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The physical plane of the welding

Use the upper horizontal coordinate on both sides. Near a seam point, the local parameter
is the holomorphic trace extension in the upper half and the lower coordinate elsewhere.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.ConformalWelding

open _root_.Complex Set Filter Topology

/-- The lower coordinate changes only the real part. -/
def point (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℂ := ⟨φ p.1, p.2⟩

/-- Evaluate a pair on the physical plane, applying the boundary correspondence to the real
coordinate on and below the axis. -/
def physical (φ : ℝ → ℝ) (W : Pair) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.2 then W.1 (point id p) else W.2 (point φ p)

/-- A local complex coordinate with inverse germs and a rule for expressing holomorphic pairs
in that coordinate. -/
structure Parameter (φ : ℝ → ℝ) (p : ℝ × ℝ) where
  toFun : ℝ × ℝ → ℂ
  inv : ℂ → ℝ × ℝ
  direct : ContinuousAt toFun p
  back : Tendsto inv (𝓝 (toFun p)) (𝓝 p)
  left : ∀ᶠ t in 𝓝 p, inv (toFun t) = t
  right : ∀ᶠ w in 𝓝 (toFun p), toFun (inv w) = w
  expression : ∀ W : Pair, HolomorphicPair φ W → ∃ V : ℂ → ℂ,
    AnalyticAt ℂ V (toFun p) ∧ physical φ W =ᶠ[𝓝 p] V ∘ toFun

variable {φ : ℝ → ℝ} {W : Pair}

/-- Continuity of the real coordinate change when the boundary identification is continuous. -/
theorem point_continuous (h : Continuous φ) : Continuous (point φ) := by
  unfold point
  simp only [mk_eq_add_mul_I]
  exact (continuous_ofReal.comp (h.comp continuous_fst)).add
    ((continuous_ofReal.comp continuous_snd).mul continuous_const)

/-- Every point of the physical plane admits a parameter if the boundary correspondence
is an order isomorphism and admits a chart at each real point. -/
theorem parameter_exists (φ : ℝ ≃o ℝ)
    (hc : ∀ x : ℝ, ∃ e : OpenPartialHomeomorph ℂ ℂ, Chart φ e ∧ (x : ℂ) ∈ e.source)
    (p : ℝ × ℝ) : Nonempty (Parameter φ p) := by
  have hp₁ := point_continuous (φ := id) continuous_id
  have hp₂ := point_continuous φ.continuous
  let b (z : ℂ) := (φ.symm z.re, z.im)
  have hb : Continuous b := (φ.symm.continuous.comp continuous_re).prodMk continuous_im
  have hb₁ (z : ℂ) : point φ (b z) = z := by simp [point, b]
  have hb₂ (q : ℝ × ℝ) : b (point φ q) = q := by simp [point, b]
  rcases lt_trichotomy 0 p.2 with h | h | h
  · refine ⟨point id, fun z => (z.re, z.im), hp₁.continuousAt,
      (continuous_re.prodMk continuous_im).tendsto _, Eventually.of_forall fun _ => rfl,
      Eventually.of_forall fun _ => rfl, ?_⟩
    intro W hw
    refine ⟨W.1, hw.above.analyticOnNhd (isOpen_lt continuous_const continuous_im) _ h, ?_⟩
    filter_upwards [(continuous_snd.tendsto p).eventually (eventually_gt_nhds h)] with t ht
    exact ite_eq_left ht
  · obtain ⟨e, he, hx⟩ := hc p.1
    have he₁ : point id p = (p.1 : ℂ) := by apply _root_.Complex.ext <;> simp [point, h.symm]
    have he₂ : point φ p = (φ p.1 : ℂ) := by apply _root_.Complex.ext <;> simp [point, h.symm]
    have hr := he.trace p.1 hx
    have ht : (φ p.1 : ℂ) ∈ e.target := hr ▸ e.map_source hx
    let k (t : ℝ × ℝ) := if 0 < t.2 then e (point id t) else point φ t
    let j (w : ℂ) := if 0 < w.im then ((e.symm w).re, (e.symm w).im) else b w
    have hk : k p = (φ p.1 : ℂ) := by simp [k, h.symm, he₂]
    have hm : Tendsto (e ∘ point id) (𝓝 p) (𝓝 (φ p.1 : ℂ)) := by
      rw [← hr, ← he₁]
      exact ((e.continuousAt (he₁.symm ▸ hx)).comp hp₁.continuousAt).tendsto
    have hlow : Tendsto (point φ) (𝓝 p) (𝓝 (φ p.1 : ℂ)) := he₂ ▸ hp₂.tendsto p
    have hj : Tendsto (fun w => ((e.symm w).re, (e.symm w).im)) (𝓝 (φ p.1 : ℂ)) (𝓝 p) := by
      have hu := (continuous_re.prodMk continuous_im).continuousAt.comp (e.symm.continuousAt ht)
      have hu' : ((e.symm (φ p.1)).re, (e.symm (φ p.1)).im) = p := by
        rw [← hr, e.left_inv hx, ← he₁]
        rfl
      have hv := hu.tendsto
      simp only [Function.comp_apply, hu'] at hv
      exact hv
    have hj' : Tendsto b (𝓝 (φ p.1 : ℂ)) (𝓝 p) := by
      rw [← he₂]
      simpa only [hb₂] using hb.tendsto (point φ p)
    refine ⟨k, j, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ContinuousAt, hk]
      exact Tendsto.if' hm hlow
    · rw [hk]
      exact Tendsto.if' hj hj'
    · have hp : point id p ∈ e.source := he₁.symm ▸ hx
      filter_upwards [(hp₁.tendsto p).eventually (e.open_source.eventually_mem hp)] with t ht'
      by_cases ht₂ : 0 < t.2
      · have hpos := (he.side (point id t) ht').mpr ht₂
        simp only [k, j, ite_eq_left ht₂, ite_eq_left hpos, e.left_inv ht']
        rfl
      · simp [k, j, ht₂, point, b]
    · rw [hk]
      filter_upwards [e.open_target.eventually_mem ht] with w hw
      by_cases hw' : 0 < w.im
      · have ha := (he.side _ (e.map_target hw)).mp (by rw [e.right_inv hw]; exact hw')
        simp only [j, k, ite_eq_left hw', ite_eq_left ha]
        exact e.right_inv hw
      · rw [show j w = b w from ite_eq_right hw', show k (b w) = point φ (b w) from
          ite_eq_right hw', hb₁]
    · intro W hw
      obtain ⟨V, hv, hu, hl⟩ := hw.germ p.1 e he hx
      refine ⟨V, by rwa [hk], ?_⟩
      have htop : Tendsto (point id) (𝓝 p) (𝓝 (p.1 : ℂ)) := he₁ ▸ hp₁.tendsto p
      filter_upwards [htop.eventually hu, hlow.eventually hl] with t htu htl
      by_cases ha : 0 < t.2
      · simp only [physical, Function.comp_apply, k, ite_eq_left ha]
        exact htu ha.le
      · simp only [physical, Function.comp_apply, k, ite_eq_right ha]
        exact htl (le_of_not_gt ha)
  · refine ⟨point φ, b, hp₂.continuousAt, ?_, Eventually.of_forall hb₂,
      Eventually.of_forall hb₁, ?_⟩
    · simpa only [hb₂] using hb.tendsto (point φ p)
    intro W hw
    refine ⟨W.2, hw.below.analyticOnNhd (isOpen_lt continuous_im continuous_const) _ h, ?_⟩
    filter_upwards [(continuous_snd.tendsto p).eventually (eventually_lt_nhds h)] with t ht
    exact ite_eq_right (not_lt.mpr (le_of_lt ht))

/-- A holomorphic pair is continuous in the physical plane when parameters exist everywhere. -/
theorem HolomorphicPair.continuous (hw : HolomorphicPair φ W)
    (hp : ∀ p, Nonempty (Parameter φ p)) : Continuous (physical φ W) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨k⟩ := hp p
  obtain ⟨V, hv, he⟩ := k.expression W hw
  exact (hv.continuousAt.comp k.direct).congr he.symm

/-- In a local parameter, a local maximum of the distance to a fixed complex number
forces the holomorphic pair to be locally constant. -/
theorem HolomorphicPair.max (hw : HolomorphicPair φ W) {p : ℝ × ℝ} (k : Parameter φ p)
    (c : ℂ) (hm : IsLocalMax (fun z => ‖physical φ W z - c‖) p) :
    ∀ᶠ z in 𝓝 p, physical φ W z = physical φ W p := by
  obtain ⟨V, hv, he⟩ := k.expression W hw
  have hmax : IsLocalMax (norm ∘ fun w => V w - c) (k.toFun p) := by
    filter_upwards [k.back.eventually hm, k.back.eventually he, k.right] with w h h' h''
    change ‖physical φ W (k.inv w) - c‖ ≤ ‖physical φ W p - c‖ at h
    rw [h', he.self_of_nhds, Function.comp_apply, h''] at h
    exact h
  have h := eventually_eq_of_isLocalMax_norm
    ((hv.sub analyticAt_const).eventually_analyticAt.mono fun _ ht => ht.differentiableAt) hmax
  filter_upwards [k.direct.tendsto.eventually h, he] with z hz hz'
  rw [hz', he.self_of_nhds]
  exact sub_left_inj.mp hz

end MathlibExt.Analysis.ConformalWelding
