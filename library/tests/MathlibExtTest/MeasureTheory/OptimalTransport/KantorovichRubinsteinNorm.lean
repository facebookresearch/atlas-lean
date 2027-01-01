/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.OptimalTransport.KantorovichRubinsteinNorm
import Mathlib.Tactic

/-!
# Tests for the Kantorovich–Rubinstein misfit between signed signals

* the `ℓ¹` distance is not the supremum distance of `Fin d → ℝ`;
* on `Ω = [0, 1] ⊆ ℝ` (`Fin 1 → ℝ`) the coordinate function is in the ball `BL₁¹(Ω)` and its double
  is not, and a constant above the bound is not;
* the main theorem applies to `Ω = [0, 1]` and, for `d = 0`, to the one-point space;
* the pairing with the zero function is zero.
-/

open MeasureTheory
open MathlibExt.MeasureTheory.KantorovichRubinsteinNorm

namespace MathlibExtTest.MeasureTheory.OptimalTransport.KantorovichRubinsteinNorm

-- The `ℓ¹` distance of `(1, 2)` and `(4, -2)` is `3 + 4 = 7`.
example : l1Dist (![1, 2] : Fin 2 → ℝ) ![4, -2] = 7 := by
  norm_num [l1Dist, Fin.sum_univ_two]

-- It is `2` between `(0, 0)` and `(1, 1)`, where the supremum distance is `1`.
example : l1Dist (![0, 0] : Fin 2 → ℝ) ![1, 1] = 2 := by
  norm_num [l1Dist, Fin.sum_univ_two]

-- It is the distance of Mathlib's `ℓ¹` product space.
example : l1Dist (![0, 0] : Fin 2 → ℝ) ![1, 1] = dist (WithLp.toLp 1 (![0, 0] : Fin 2 → ℝ))
    (WithLp.toLp 1 (![1, 1] : Fin 2 → ℝ)) :=
  l1Dist_eq_dist _ _

example : dist (![0, 0] : Fin 2 → ℝ) ![1, 1] = 1 := by
  rw [dist_pi_def]
  simp [Fin.univ_succ]

/-- The unit interval in `Fin 1 → ℝ`. -/
def unitInterval1 : Set (Fin 1 → ℝ) := Set.Icc 0 1

/-- The coordinate function on the unit interval. -/
def coord : C(unitInterval1, ℝ) :=
  ⟨fun x => (x : Fin 1 → ℝ) 0, (continuous_apply 0).comp continuous_subtype_val⟩

private theorem mem_unitInterval1 {x : Fin 1 → ℝ} (hx : x ∈ unitInterval1) : 0 ≤ x 0 ∧ x 0 ≤ 1 :=
  ⟨hx.1 0, hx.2 0⟩

-- The coordinate function is `1`-Lipschitz for the `ℓ¹` distance and bounded by `1`.
private theorem coord_mem : coord ∈ boundedLipschitzBall unitInterval1 1 := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp [coord, l1Dist]
  · have := mem_unitInterval1 x.2
    simp only [coord, ContinuousMap.coe_mk]
    rw [abs_of_nonneg this.1]
    exact this.2

instance : CompactSpace unitInterval1 := isCompact_iff_compactSpace.mp isCompact_Icc

-- On the compact set `Ω` the bound is the supremum norm: `‖coord‖ ≤ 1`.
example : ‖coord‖ ≤ 1 := by
  exact ((mem_boundedLipschitzBall_iff_norm_le (by norm_num) coord).mp coord_mem).2

-- Its double is not `1`-Lipschitz: at `x = 1`, `y = 0` the difference is `2` and the distance `1`.
example : (2 : ℝ) • coord ∉ boundedLipschitzBall unitInterval1 1 := by
  intro h
  have h1 := h.1 ⟨1, by simp [unitInterval1]⟩ ⟨0, by simp [unitInterval1]⟩
  norm_num [coord, l1Dist] at h1

-- A constant larger than the bound is not in the ball.
example : (2 : C(unitInterval1, ℝ)) ∉ boundedLipschitzBall unitInterval1 1 := by
  intro h
  have h2 := h.2 ⟨0, by simp [unitInterval1]⟩
  have h3 : ((2 : C(unitInterval1, ℝ)) ⟨0, by simp [unitInterval1]⟩) = 2 := rfl
  rw [h3] at h2
  norm_num at h2

-- The ball is empty for a negative bound.
example (φ : C(unitInterval1, ℝ)) : φ ∉ boundedLipschitzBall unitInterval1 (-1) := by
  intro h
  have h2 := h.2 ⟨0, by simp [unitInterval1]⟩
  linarith [abs_nonneg (φ ⟨0, by simp [unitInterval1]⟩)]

private theorem isCompact_unitInterval1 : IsCompact unitInterval1 := isCompact_Icc

private theorem nonempty_unitInterval1 : unitInterval1.Nonempty :=
  Set.nonempty_Icc.mpr (Pi.le_def.mpr fun _ => zero_le_one)

-- The main theorem on `[0, 1]` with `M = 1`: the norm vanishes only at zero.
example (h : Lp ℝ 1 (lebesgueOn unitInterval1)) :
    krNorm unitInterval1 1 h = 0 ↔ h = 0 :=
  (kantorovichRubinstein_misfit unitInterval1 isCompact_unitInterval1 nonempty_unitInterval1 1
    one_pos).1.2.2.1 h

-- The triangle inequality for two signals.
example (h k : Lp ℝ 1 (lebesgueOn unitInterval1)) :
    krNorm unitInterval1 1 (h + k) ≤ krNorm unitInterval1 1 h + krNorm unitInterval1 1 k :=
  (kantorovichRubinstein_misfit unitInterval1 isCompact_unitInterval1 nonempty_unitInterval1 1
    one_pos).1.2.2.2.2 h k

-- The misfit is at most `M` times the `L¹` distance of the signals.
example (f g : Lp ℝ 1 (lebesgueOn unitInterval1)) :
    krMisfit unitInterval1 1 f g ≤ 1 * ‖f - g‖ := by
  have h := kantorovichRubinstein_misfit unitInterval1 isCompact_unitInterval1
    nonempty_unitInterval1 1 one_pos
  rw [h.1.1 f g]
  exact (h.1.2.1 (f - g)).2

-- Replacing both signals by their negatives does not change the misfit.
example (f g : Lp ℝ 1 (lebesgueOn unitInterval1)) :
    krMisfit unitInterval1 1 (-f) (-g) = krMisfit unitInterval1 1 f g := by
  have h := kantorovichRubinstein_misfit unitInterval1 isCompact_unitInterval1
    nonempty_unitInterval1 1 one_pos
  rw [h.1.1, h.1.1]
  have := h.1.2.2.2.1 (-1) (f - g)
  rw [show (-f) - (-g) = (-1 : ℝ) • (f - g) by simp [sub_eq_add_neg, add_comm]]
  rw [this]
  simp

-- Existence of a maximizer, and of a subgradient, for any two signals.
example (f g : Lp ℝ 1 (lebesgueOn unitInterval1)) :
    ∃ g' ∈ MetaMathlibExt.convexSubdifferential
      (fun f' : Lp ℝ 1 (lebesgueOn unitInterval1) =>
        (krMisfit unitInterval1 1 f' g : EReal)) f, True := by
  have h := kantorovichRubinstein_misfit unitInterval1 isCompact_unitInterval1
    nonempty_unitInterval1 1 one_pos
  obtain ⟨φ, hφ⟩ := h.2.1 f g
  exact ⟨blPairing unitInterval1 1 φ, h.2.2 f g φ hφ, trivial⟩

-- The functional of the pairing with a maximizer is `h ↦ ∫ φ h`.
example (f g : Lp ℝ 1 (lebesgueOn unitInterval1)) :
    ∃ φ : boundedLipschitzBall unitInterval1 1,
      blPairing unitInterval1 1 φ (f - g) = krMisfit unitInterval1 1 f g := by
  have h := kantorovichRubinstein_misfit unitInterval1 isCompact_unitInterval1
    nonempty_unitInterval1 1 one_pos
  obtain ⟨φ, hφ⟩ := h.2.1 f g
  refine ⟨φ, ?_⟩
  rw [blPairing_apply, ← hφ]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with x hx
  simp only [hx, Pi.sub_apply]

-- The pairing with the zero function is zero.
example (h : Lp ℝ 1 (lebesgueOn unitInterval1))
    (hmem : (0 : C(unitInterval1, ℝ)) ∈ boundedLipschitzBall unitInterval1 1) :
    blPairing unitInterval1 1 ⟨0, hmem⟩ h = 0 := by
  simp [blPairing_apply]

-- Dimension `0`: `Fin 0 → ℝ` is a point, `Ω = univ` is compact and nonempty.
example (h : Lp ℝ 1 (lebesgueOn (Set.univ : Set (Fin 0 → ℝ)))) :
    krNorm (Set.univ : Set (Fin 0 → ℝ)) 1 h ≤ 1 * ‖h‖ :=
  ((kantorovichRubinstein_misfit (Set.univ : Set (Fin 0 → ℝ)) isCompact_univ Set.univ_nonempty 1
    one_pos).1.2.1 h).2

end MathlibExtTest.MeasureTheory.OptimalTransport.KantorovichRubinsteinNorm
