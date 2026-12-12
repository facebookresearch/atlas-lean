/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.RiccatiComparison
public import MathlibExt.Geometry.AlexandrovGeometry.ModelTrigQuotient

/-!
# Comparison with the model Riccati solution

The quotient `cs_κ / sn_κ` of the model functions `AlexandrovGeometry.modelCos` and
`AlexandrovGeometry.modelSin` solves the Riccati equation `y' + y ^ 2 + κ = 0`
(`AlexandrovGeometry.hasDerivAt_modelCos_div_modelSin`) and behaves like `1 / t` near `0⁺`. This
file compares solutions of the Riccati inequalities `u' + u ^ 2 + κ ≤ 0` and `≥ 0` with it, using
the general comparison theorems of `MathlibExt.Analysis.ODE.RiccatiComparison`. Throughout,
`b ≤ π / √κ` when `κ > 0`, so that `sn_κ` has no zero on `(0, b)`.

## Main results

* `AlexandrovGeometry.riccati_le_modelCos_div_modelSin`: from the singular point `0`, if
  `u' + u ^ 2 + κ ≤ 0` on `(0, b)` and `u - cs_κ / sn_κ` has nonpositive upper limit at `0⁺`, then
  `u ≤ cs_κ / sn_κ` on `(0, b)`; `riccati_le_modelCos_div_modelSin_of_tendsto_sub_inv` takes the
  hypothesis on `u t - 1 / t` instead.
* `AlexandrovGeometry.modelCos_div_modelSin_le_riccati`: the reverse comparison from `0`.
* `AlexandrovGeometry.riccati_le_modelCos_div_modelSin_of_le_left` and
  `AlexandrovGeometry.modelCos_div_modelSin_le_riccati_of_le_left`: both comparisons from a point
  `a > 0`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018, Theorem 11.6 (in
  dimension one).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology

namespace AlexandrovGeometry

variable {κ a b : ℝ} {u u' : ℝ → ℝ}

/-- On `(0, b)`, with `b ≤ π / √κ` when `κ > 0`, the model sine has no zero. -/
private theorem modelSin_ne_zero_of_mem (hb : 0 < κ → b ≤ Real.pi / √κ) {t : ℝ}
    (ht : t ∈ Ioo 0 b) : modelSin κ t ≠ 0 :=
  (modelSin_pos ht.1 fun hκ ↦ ht.2.trans_le (hb hκ)).ne'

/-- Near `0⁺`, the model Riccati solution is positive. -/
private theorem eventually_nonneg_modelCos_div_modelSin (κ : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ modelCos κ t / modelSin κ t := by
  have hcs : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < modelCos κ t := by
    have h := (hasDerivAt_modelCos κ 0).continuousAt.tendsto
    rw [modelCos_zero_right] at h
    exact (h.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds one_pos)
  have hsn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < modelSin κ t := by
    rcases le_or_gt κ 0 with hκ | hκ
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact modelSin_pos ht fun h ↦ absurd h (not_lt.mpr hκ)
    · filter_upwards [Ioo_mem_nhdsGT (div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ))] with t ht
      exact modelSin_pos ht.1 fun _ ↦ ht.2
  filter_upwards [hcs, hsn] with t h1 h2
  exact (div_pos h1 h2).le

/-- **Comparison with the model Riccati solution from the singular point `0`.** Let `b ≤ π / √κ`
if `κ > 0`, and let `u` be differentiable on `(0, b)` with `u' + u ^ 2 + κ ≤ 0` there. If
`u - cs_κ / sn_κ` has nonpositive upper limit at `0⁺` (for every `ε > 0`,
`u t - cs_κ t / sn_κ t < ε` for small `t > 0`), then `u ≤ cs_κ / sn_κ` on `(0, b)`. -/
theorem riccati_le_modelCos_div_modelSin (hb : 0 < κ → b ≤ Real.pi / √κ)
    (hu : ∀ t ∈ Ioo 0 b, HasDerivAt u (u' t) t) (hricc : ∀ t ∈ Ioo 0 b, u' t + u t ^ 2 + κ ≤ 0)
    (hlim : ∀ ε > 0, ∀ᶠ t in 𝓝[>] 0, u t - modelCos κ t / modelSin κ t < ε) :
    ∀ t ∈ Ioo 0 b, u t ≤ modelCos κ t / modelSin κ t :=
  riccati_le_of_eventually_sub_lt hu
    (fun t ht ↦ hasDerivAt_modelCos_div_modelSin (modelSin_ne_zero_of_mem hb ht))
    (fun t ht ↦ by linarith [hricc t ht]) ⟨0, eventually_nonneg_modelCos_div_modelSin κ⟩ hlim

/-- **Comparison with the model Riccati solution from `0`, in terms of `1 / t`.** Let
`b ≤ π / √κ` if `κ > 0`, and let `u` be differentiable on `(0, b)` with `u' + u ^ 2 + κ ≤ 0` there.
If `u t - 1 / t` tends to `L ≤ 0` as `t → 0⁺`, then `u ≤ cs_κ / sn_κ` on `(0, b)`. -/
theorem riccati_le_modelCos_div_modelSin_of_tendsto_sub_inv {L : ℝ}
    (hb : 0 < κ → b ≤ Real.pi / √κ) (hu : ∀ t ∈ Ioo 0 b, HasDerivAt u (u' t) t)
    (hricc : ∀ t ∈ Ioo 0 b, u' t + u t ^ 2 + κ ≤ 0)
    (hlim : Tendsto (fun t ↦ u t - t⁻¹) (𝓝[>] 0) (𝓝 L)) (hL : L ≤ 0) :
    ∀ t ∈ Ioo 0 b, u t ≤ modelCos κ t / modelSin κ t := by
  have h := hlim.sub (tendsto_modelCos_div_modelSin_sub_inv κ)
  rw [sub_zero] at h
  refine riccati_le_modelCos_div_modelSin hb hu hricc fun _ hε ↦ ?_
  filter_upwards [h.eventually (Iio_mem_nhds (hL.trans_lt hε))] with t ht
  simpa using ht

/-- **Reverse comparison with the model Riccati solution from `0`.** Let `b ≤ π / √κ` if `κ > 0`,
and let `u` be differentiable on `(0, b)` with `u' + u ^ 2 + κ ≥ 0` there. If
`cs_κ / sn_κ - u` has nonpositive upper limit at `0⁺`, then `cs_κ / sn_κ ≤ u` on `(0, b)`. -/
theorem modelCos_div_modelSin_le_riccati (hb : 0 < κ → b ≤ Real.pi / √κ)
    (hu : ∀ t ∈ Ioo 0 b, HasDerivAt u (u' t) t) (hricc : ∀ t ∈ Ioo 0 b, 0 ≤ u' t + u t ^ 2 + κ)
    (hlim : ∀ ε > 0, ∀ᶠ t in 𝓝[>] 0, modelCos κ t / modelSin κ t - u t < ε) :
    ∀ t ∈ Ioo 0 b, modelCos κ t / modelSin κ t ≤ u t := by
  refine riccati_le_of_eventually_sub_lt
    (fun t ht ↦ hasDerivAt_modelCos_div_modelSin (modelSin_ne_zero_of_mem hb ht)) hu
    (fun t ht ↦ by linarith [hricc t ht]) ⟨-1, ?_⟩ hlim
  filter_upwards [hlim 1 one_pos, eventually_nonneg_modelCos_div_modelSin κ] with t h1 h2
  linarith

/-- **Comparison with the model Riccati solution from a regular point.** Let `0 < a`, let
`b ≤ π / √κ` if `κ > 0`, and let `u` be continuous at `a` from the right and differentiable on
`(a, b)` with `u' + u ^ 2 + κ ≤ 0` there. If `u a ≤ cs_κ a / sn_κ a`, then `u ≤ cs_κ / sn_κ` on
`[a, b)`. -/
theorem riccati_le_modelCos_div_modelSin_of_le_left (ha : 0 < a)
    (hb : 0 < κ → b ≤ Real.pi / √κ) (huc : ContinuousWithinAt u (Ici a) a)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t) (hricc : ∀ t ∈ Ioo a b, u' t + u t ^ 2 + κ ≤ 0)
    (hinit : u a ≤ modelCos κ a / modelSin κ a) :
    ∀ t ∈ Ico a b, u t ≤ modelCos κ t / modelSin κ t := fun t ht ↦
  riccati_le_of_le_left huc
    (hasDerivAt_modelCos_div_modelSin (modelSin_ne_zero_of_mem hb
      ⟨ha, ht.1.trans_lt ht.2⟩)).continuousAt.continuousWithinAt hu
    (fun s hs ↦ hasDerivAt_modelCos_div_modelSin
      (modelSin_ne_zero_of_mem hb ⟨ha.trans hs.1, hs.2⟩))
    (fun s hs ↦ by linarith [hricc s hs]) hinit t ht

/-- **Reverse comparison with the model Riccati solution from a regular point.** Let `0 < a`, let
`b ≤ π / √κ` if `κ > 0`, and let `u` be continuous at `a` from the right and differentiable on
`(a, b)` with `u' + u ^ 2 + κ ≥ 0` there. If `cs_κ a / sn_κ a ≤ u a`, then `cs_κ / sn_κ ≤ u` on
`[a, b)`. -/
theorem modelCos_div_modelSin_le_riccati_of_le_left (ha : 0 < a)
    (hb : 0 < κ → b ≤ Real.pi / √κ) (huc : ContinuousWithinAt u (Ici a) a)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t) (hricc : ∀ t ∈ Ioo a b, 0 ≤ u' t + u t ^ 2 + κ)
    (hinit : modelCos κ a / modelSin κ a ≤ u a) :
    ∀ t ∈ Ico a b, modelCos κ t / modelSin κ t ≤ u t := fun t ht ↦
  riccati_le_of_le_left
    (hasDerivAt_modelCos_div_modelSin (modelSin_ne_zero_of_mem hb
      ⟨ha, ht.1.trans_lt ht.2⟩)).continuousAt.continuousWithinAt huc
    (fun s hs ↦ hasDerivAt_modelCos_div_modelSin
      (modelSin_ne_zero_of_mem hb ⟨ha.trans hs.1, hs.2⟩)) hu
    (fun s hs ↦ by linarith [hricc s hs]) hinit t ht

end AlexandrovGeometry
