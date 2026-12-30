/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.KazhdanPropertyT
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Linarith

/-!
# Compact groups have Kazhdan's property (T)

The entire group is a Kazhdan set with constant `1/2`. The Haar integral of the orbit of
an almost invariant vector is fixed. The displacement bound keeps this integral nonzero,
without assuming that Haar measure has total mass one.

## Main result

* `MathlibExt.GroupTheory.CompactFixed.compactPair` gives property (T), the explicit pair and
  the corresponding fixed-vector statement for unit vectors.
-/

namespace MathlibExt.GroupTheory.CompactFixed

open MeasureTheory Set MathlibExt.GroupTheory.KazhdanPropertyTWanted

universe u

/-- Every compact Hausdorff topological group `G` has Kazhdan's property (T). More precisely,
`(Set.univ, 1/2)` is a Kazhdan pair. In every strongly continuous unitary representation `ρ`
on a complex Hilbert space in the universe of `G`, if a unit vector `x` satisfies
`‖ρ g x - x‖ < 1/2` for all `g`, some nonzero vector is fixed by every `g`. The explicit
constant and the unit-vector statement are derived here.

Source: [Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*
(New Mathematical Monographs 11, Cambridge University Press, 2008, DOI 10.1017/CBO9780511542749,
Chapter 1, Theorem 1.1.6)][bekka2008kazhdan] (not read; unverified). -/
public theorem compactPair (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] :
    HasPropertyT G ∧ IsKazhdanPair (univ : Set G) (1 / 2) ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (ρ : Representation ℂ G E), (∀ g x, ‖ρ g x‖ = ‖x‖) → (∀ x, Continuous fun g => ρ g x) →
      ∀ x : E, ‖x‖ = 1 → (∀ g : G, ‖ρ g x - x‖ < 1 / 2) →
        ∃ y : E, y ≠ 0 ∧ ∀ g, ρ g y = y := by
  have pair : IsKazhdanPair (univ : Set G) (1 / 2) := by
    refine ⟨isCompact_univ, one_half_pos, ?_⟩
    intro E _ _ _ ρ hiso hcont ⟨x, hx, hmove⟩
    borelize G
    let μ : Measure G := Measure.haar
    let f (g : G) := ρ g x
    have hf : Integrable f μ :=
      (hcont x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    refine ⟨∫ g, f g ∂μ, ?_, ?_⟩
    · intro hzero
      have hm : 0 < μ.real univ := measureReal_univ_pos
      have estimate : ‖∫ g, f g - x ∂μ‖ ≤ 1 / 2 * ‖x‖ * μ.real univ :=
        norm_integral_le_of_norm_le_const
          (Filter.Eventually.of_forall fun g => (hmove g (mem_univ g)).le)
      rw [integral_sub hf (integrable_const x), hzero, zero_sub, norm_neg, integral_const,
        norm_smul, Real.norm_eq_abs, abs_of_pos hm] at estimate
      linarith [mul_pos hm (norm_pos_iff.mpr hx)]
    · intro g
      let L : E →ₗᵢ[ℂ] E := ⟨ρ g, hiso g⟩
      calc
        ρ g (∫ h, f h ∂μ) = ∫ h, L (f h) ∂μ := (L.integral_comp_comm f).symm
        _ = ∫ h, f (g * h) ∂μ := by
          congr 1
          funext h
          exact (DFunLike.congr_fun (ρ.map_mul g h) x).symm
        _ = ∫ h, f h ∂μ := integral_mul_left_eq_self f g
  refine ⟨⟨univ, 1 / 2, pair⟩, pair, ?_⟩
  intro E _ _ _ ρ hiso hcont x hx hmove
  refine pair.2.2 E ρ hiso hcont ⟨x, norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero), ?_⟩
  intro g _
  simpa only [hx, mul_one] using hmove g

end MathlibExt.GroupTheory.CompactFixed
