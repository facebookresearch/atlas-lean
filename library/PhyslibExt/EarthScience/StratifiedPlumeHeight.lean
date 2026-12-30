/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rise height of a plume in uniform stratification

A positive change of length scale reduces both the buoyancy frequency and source flux to one.

## i. Overview

Consider a steady axisymmetric top-hat plume in a still Boussinesq fluid. The ambient
buoyancy frequency is `N > 0`. For an upward density gradient `-β`, its square is `g β / ρ₀`.
At radius `R`, upward speed `w` and signed buoyancy `b`, the bulk fluxes are volume
`Q = π R² w`, specific momentum `M = Q w` and buoyancy `B = Q b`. The balances are
stated directly in the fluxes, so no density contrast at the ideal source is needed.

With `L = (F₀ / N³)^(1/4)`, the flux scales are `N L³`, `N² L⁴` and `F₀`. They follow
from the top-hat balances. The top is determined by vanishing upward speed `M / Q`.
The height multiplier is attached to a given dimensionless branch. Existence and
uniqueness of the branch are outside the result.

## ii. Key results

* `BalanceAt.normalize` rescales the three local flux equations and both positivity conditions.
* `IsRisingBranch.normalize` transports the source and top limits and gives the physical height.
* `IsRisingBranch.height_of_same_speed` recovers height from a fixed scaled speed profile.

## iii. Table of contents

* A. Rising plume model
* B. Length scale and local balances
* C. Source and top limits
* D. Height for a fixed dimensionless profile

## iv. References

* [B. Cushman-Roisin, *Environmental Fluid Mechanics: Plumes & Thermals*
  (Dartmouth ENGS 151, Spring 2026, pp. 3, 5–6, 11)][cushman2026plumes] gives the balances,
  length scale, levels of neutral buoyancy and rest, and density gradient convention.
* [K. A. Emanuel, *Atmospheric Convection*
  (§2.7, p. 28, (2.7.5)–(2.7.7), and §2.8, pp. 35–36)][emanuel1994convection]
  gives the top-hat model and discusses the height scaling.
-/

namespace PhyslibExt.EarthScience.StratifiedPlume

open Filter Set Topology

/-! ## A. Rising plume model -/

/-- Positive volume and momentum fluxes and the three top-hat balances at height `z`.
The buoyancy flux is signed, including during overshoot above neutral buoyancy.

Source: [K. A. Emanuel, *Atmospheric Convection*
(§2.7, p. 28, (2.7.5)–(2.7.7))][emanuel1994convection]. -/
public structure BalanceAt (N α : ℝ) (Q M B : ℝ → ℝ) (z : ℝ) : Prop where
  /-- The plume carries a positive volume flux. -/
  q_pos : 0 < Q z
  /-- The specific momentum flux is positive during ascent. -/
  m_pos : 0 < M z
  /-- The volume flux derivative is positive when `α > 0`. -/
  dQ : HasDerivAt Q (2 * α * Real.sqrt (Real.pi * M z)) z
  /-- The local buoyancy drives the change in momentum. -/
  dM : HasDerivAt M (Q z * B z / M z) z
  /-- The buoyancy flux derivative is `-N² Q`, negative when `N ≠ 0`. -/
  dB : HasDerivAt B (-(N ^ 2) * Q z) z

/-- A rising branch requires positive `N`, `F₀`, `α` and `H`, with positive `Q` and `M`
and the three top-hat balances on `(0, H)`. As `z ↓ 0`, the fluxes `(Q, M, B)` tend
to `(0, 0, F₀)`. As `z ↑ H`, the speed `M / Q` tends to zero.

Source: [B. Cushman-Roisin, *Environmental Fluid Mechanics: Plumes & Thermals*
(Dartmouth ENGS 151, Spring 2026, pp. 3, 5–6)][cushman2026plumes]. -/
public structure IsRisingBranch (N F₀ α H : ℝ) (Q M B : ℝ → ℝ) : Prop where
  /-- Positive buoyancy frequency for uniform stable stratification. -/
  frequency_pos : 0 < N
  /-- The point source supplies positive buoyancy flux. -/
  source_pos : 0 < F₀
  /-- The entrainment coefficient is positive. -/
  entrainment_pos : 0 < α
  /-- The plume rises to a positive height. -/
  height_pos : 0 < H
  /-- The balances hold throughout the open rising branch. -/
  balance : ∀ z ∈ Ioo 0 H, BalanceAt N α Q M B z
  /-- The source has vanishing volume flux. -/
  sourceQ : Tendsto Q (𝓝[>] 0) (𝓝 0)
  /-- The source has vanishing momentum flux. -/
  sourceM : Tendsto M (𝓝[>] 0) (𝓝 0)
  /-- The limiting source buoyancy flux is `F₀`. -/
  sourceB : Tendsto B (𝓝[>] 0) (𝓝 F₀)
  /-- Upward speed tends to zero at the top of the ascent. -/
  top : Tendsto (fun z => M z / Q z) (𝓝[<] H) (𝓝 0)

/-! ## B. Length scale and local balances -/

/-- Length scale of a plume of source flux `F₀` at buoyancy frequency `N`.

Source: [B. Cushman-Roisin, *Environmental Fluid Mechanics: Plumes & Thermals*
(Dartmouth ENGS 151, Spring 2026, pp. 5–6)][cushman2026plumes]. -/
@[expose] public noncomputable def lengthScale (N F₀ : ℝ) : ℝ :=
  (F₀ / N ^ 3) ^ (1 / 4 : ℝ)

variable {N F₀ α H : ℝ} {Q M B : ℝ → ℝ}

/-- For `N > 0` and `F₀ > 0`, the length scale is strictly positive. -/
public lemma lengthScale_pos (hN : 0 < N) (hF : 0 < F₀) : 0 < lengthScale N F₀ :=
  Real.rpow_pos_of_pos (by positivity) _

/-- For `N > 0` and `F₀ > 0`, the fourth power of the length scale equals `F₀ / N³`. -/
public lemma lengthScale_pow_four (hN : 0 < N) (hF : 0 < F₀) :
    (lengthScale N F₀) ^ 4 = F₀ / N ^ 3 := by
  unfold lengthScale
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- For `N > 0` and `F₀ > 0`, set `L = (F₀ / N³)^(1/4)`. If the balances hold at `L x`,
dividing the three fluxes by `N L³`, `N² L⁴` and `F₀` gives the balances at `x` with unit
frequency and unchanged `α`. The volume and momentum fluxes remain positive. -/
public lemma BalanceAt.normalize {x : ℝ} (hN : 0 < N) (hF : 0 < F₀)
    (h : BalanceAt N α Q M B (lengthScale N F₀ * x)) :
    let L := lengthScale N F₀
    BalanceAt 1 α (fun y => Q (L * y) / (N * L ^ 3))
      (fun y => M (L * y) / (N ^ 2 * L ^ 4)) (fun y => B (L * y) / F₀) x := by
  intro L
  change BalanceAt N α Q M B (L * x) at h
  have hL : 0 < L := lengthScale_pos hN hF
  have hflux : F₀ = N ^ 3 * L ^ 4 := by
    rw [show L ^ 4 = F₀ / N ^ 3 from lengthScale_pow_four hN hF,
      mul_div_cancel₀ _ (pow_ne_zero _ hN.ne')]
  have hx : HasDerivAt (fun y => L * y) L x := by
    simpa using (hasDerivAt_id' x).const_mul L
  refine ⟨div_pos h.q_pos (by positivity), div_pos h.m_pos (by positivity), ?_, ?_, ?_⟩
  · refine ((h.dQ.comp x hx).div_const (N * L ^ 3)).congr_deriv ?_
    have hs : Real.sqrt (N ^ 2 * L ^ 4) = N * L ^ 2 := by
      rw [show N ^ 2 * L ^ 4 = (N * L ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [← mul_div_assoc, Real.sqrt_div' _ (by positivity), hs]
    field_simp
  · refine ((h.dM.comp x hx).div_const (N ^ 2 * L ^ 4)).congr_deriv ?_
    have hm := h.m_pos
    rw [hflux]
    field_simp
  · refine ((h.dB.comp x hx).div_const F₀).congr_deriv ?_
    rw [hflux]
    field_simp

/-! ## C. Source and top limits -/

private lemma scaled_speed {L : ℝ} (hN : 0 < N) (hL : 0 < L) (m q : ℝ) :
    m / (N ^ 2 * L ^ 4) / (q / (N * L ^ 3)) = m / q / (N * L) := by
  have ratio : N ^ 2 * L ^ 4 / (N * L ^ 3) = N * L := by field_simp
  rw [div_div_div_comm, ratio]

/-- For a rising branch with positive `N`, `F₀`, `α` and `H`, set `L = (F₀ / N³)^(1/4)`.
At `z = L x`, the fluxes `Q / (N L³)`, `M / (N² L⁴)` and `B / F₀` form a rising branch
with unit frequency and source buoyancy flux, unchanged `α` and top `x_* = H / L`. Thus `H = x_* L`.
The transformation of the fluxes and one-sided limits is derived here.

Source: [B. Cushman-Roisin, *Environmental Fluid Mechanics: Plumes & Thermals*
(Dartmouth ENGS 151, Spring 2026, pp. 5–6)][cushman2026plumes] and
[K. A. Emanuel, *Atmospheric Convection* (§2.8, pp. 35–36)][emanuel1994convection]. -/
public theorem IsRisingBranch.normalize (h : IsRisingBranch N F₀ α H Q M B) :
    let L := lengthScale N F₀
    IsRisingBranch 1 1 α (H / L)
      (fun x => Q (L * x) / (N * L ^ 3))
      (fun x => M (L * x) / (N ^ 2 * L ^ 4)) (fun x => B (L * x) / F₀) ∧
      H = H / L * L := by
  intro L
  have hN := h.frequency_pos
  have hF := h.source_pos
  have hL : 0 < L := lengthScale_pos hN hF
  have hc : Continuous (fun x : ℝ => L * x) := continuous_const.mul continuous_id
  have gt : MapsTo (fun x => L * x) (Ioi 0) (Ioi 0) := fun _ hx => mul_pos hL hx
  have lt : MapsTo (fun x => L * x) (Iio (H / L)) (Iio H) := by
    intro x hx
    exact (mul_comm L x).trans_lt ((lt_div_iff₀ hL).mp hx)
  have src : Tendsto (fun x => L * x) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [mul_zero] using (hc.continuousWithinAt (x := 0)).tendsto_nhdsWithin gt
  have dst : Tendsto (fun x => L * x) (𝓝[<] (H / L)) (𝓝[<] H) := by
    simpa only [mul_div_cancel₀ _ hL.ne'] using
      (hc.continuousWithinAt (x := H / L)).tendsto_nhdsWithin lt
  refine ⟨⟨one_pos, one_pos, h.entrainment_pos, div_pos h.height_pos hL, ?_, ?_, ?_, ?_, ?_⟩,
    (div_mul_cancel₀ H hL.ne').symm⟩
  · intro x hx
    exact (h.balance (L * x) ⟨gt hx.1, lt hx.2⟩).normalize hN hF
  · simpa only [Function.comp_apply, zero_div] using (h.sourceQ.comp src).div_const (N * L ^ 3)
  · simpa only [Function.comp_apply, zero_div] using
      (h.sourceM.comp src).div_const (N ^ 2 * L ^ 4)
  · simpa only [Function.comp_apply, div_self hF.ne'] using (h.sourceB.comp src).div_const F₀
  · have hv := (h.top.comp dst).div_const (N * L)
    rw [zero_div] at hv
    refine hv.congr' (Eventually.of_forall fun x => ?_)
    exact (scaled_speed hN hL (M (L * x)) (Q (L * x))).symm

/-! ## D. Height for a fixed dimensionless profile -/

variable {xStar : ℝ} {q m f : ℝ → ℝ}

-- At a shorter branch's top, the longer branch would still have positive continuous speed.
private lemma IsRisingBranch.height_le (h : IsRisingBranch N F₀ α H Q M B)
    (hs : IsRisingBranch N F₀ α xStar q m f)
    (heq : ∀ x, 0 < x → x < H → x < xStar → M x / Q x = m x / q x) :
    H ≤ xStar := by
  by_contra! hlt
  have hb := h.balance xStar ⟨hs.height_pos, hlt⟩
  have hc : ContinuousAt (fun x => M x / Q x) xStar :=
    hb.dM.continuousAt.div hb.dQ.continuousAt hb.q_pos.ne'
  have he : (fun x => M x / Q x) =ᶠ[𝓝[<] xStar] (fun x => m x / q x) := by
    filter_upwards [Ioo_mem_nhdsLT hs.height_pos] with x hx
    exact heq x hx.1 (hx.2.trans hlt) hx.2
  exact (div_pos hb.m_pos hb.q_pos).ne'
    (tendsto_nhds_unique_of_eventuallyEq hc.continuousWithinAt hs.top he)

/-- Compare two rising branches with the same `α`. The second has unit frequency,
unit source buoyancy flux and height `x_*`. Set `L = (F₀ / N³)^(1/4)`. If
`M(L x) / Q(L x) / (N L) = m(x) / q(x)` for every `0 < x < min (H / L) x_*`,
then `H = x_* L`. No uniqueness assumption on the differential equations is needed.

Source: [B. Cushman-Roisin, *Environmental Fluid Mechanics: Plumes & Thermals*
(Dartmouth ENGS 151, Spring 2026, pp. 5–6)][cushman2026plumes] and
[K. A. Emanuel, *Atmospheric Convection* (§2.8, pp. 35–36)][emanuel1994convection]
give the height scaling. The speed criterion is derived here from the branch conditions. -/
public theorem IsRisingBranch.height_of_same_speed (h : IsRisingBranch N F₀ α H Q M B)
    (hs : IsRisingBranch 1 1 α xStar q m f)
    (hprofile : let L := lengthScale N F₀
      ∀ x ∈ Ioo 0 (min (H / L) xStar), M (L * x) / Q (L * x) / (N * L) = m x / q x) :
    H = xStar * lengthScale N F₀ := by
  have hL := lengthScale_pos h.frequency_pos h.source_pos
  have hn := h.normalize.1
  apply (div_eq_iff hL.ne').mp
  apply le_antisymm
  · apply hn.height_le hs
    intro x hx h₁ h₂
    exact (scaled_speed h.frequency_pos hL _ _).trans (hprofile x ⟨hx, lt_min h₁ h₂⟩)
  · apply hs.height_le hn
    intro x hx h₂ h₁
    exact ((scaled_speed h.frequency_pos hL _ _).trans (hprofile x ⟨hx, lt_min h₁ h₂⟩)).symm

end PhyslibExt.EarthScience.StratifiedPlume
