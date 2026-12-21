/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.ExponentialLaw
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Tests for the ordinary compact-open exponential law
-/

open Set Filter ContinuousMap Topology
open scoped Topology unitInterval

namespace MathlibExtTest.CompactOpenExponentialLaw

-- A parameter outside the old two-locally-compact statement: every compact subset of the
-- rationals has empty interior. The transpose and its inverse still evaluate as prescribed.
example : ¬ LocallyCompactSpace ℚ ∧ ∃ e : C(ℚ × ℝ, ℝ) ≃ₜ C(ℚ, C(ℝ, ℝ)),
    (∀ f x y, e f x y = f (x, y)) ∧ ∀ F x y, e.symm F (x, y) = F x y := by
  constructor
  · intro h
    obtain ⟨K, hK, h₀⟩ := exists_compact_mem_nhds (0 : ℚ)
    have := mem_interior_iff_mem_nhds.mpr h₀
    rw [Rat.interior_compact_eq_empty hK] at this; exact this
  · exact ⟨Homeomorph.curryOfT2Space .., fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

-- Without inner local compactness the embedding need not be onto, even when both factors
-- are Hausdorff. The identity family on C(ℚ,I) would uncurry to discontinuous evaluation.
example : ¬ Function.Surjective (curry : C(C(ℚ, I) × ℚ, I) → C(C(ℚ, I), C(ℚ, I))) := by
  intro hs
  let F := ContinuousMap.id C(ℚ, I)
  have hev := (mem_range_curry_iff F).mp (hs F)
  let one := ContinuousMap.const ℚ (1 : I)
  have hN : {p : C(ℚ, I) × ℚ | p.1 p.2 ≠ 0} ∈ 𝓝 (one, 0) :=
    ((isOpen_ne (x := (0 : I))).preimage hev).mem_nhds
      (show one 0 ≠ (0 : I) from one_ne_zero)
  obtain ⟨N, hN, V, hV, hNV⟩ := mem_nhds_prod_iff.mp hN
  obtain ⟨⟨K, W⟩, ⟨hK, hW⟩, hKN⟩ :=
    ((nhds_basis_opens (1 : I)).nhds_continuousMapConst (X := ℚ)).mem_iff.mp hN
  obtain ⟨q, hqV, hqK⟩ := (Rat.dense_compl_compact hK).inter_open_nonempty _ isOpen_interior
    ⟨0, mem_interior_iff_mem_nhds.mpr hV⟩
  obtain ⟨g, hg, hq, hgK⟩ := CompletelyRegularSpace.completely_regular q K hK.isClosed hqK
  let u : C(ℚ, I) := ⟨g, hg⟩
  have hu : u ∈ N := hKN (show MapsTo u K W from fun z hz ↦ by
    change g z ∈ W; rw [hgK hz]; exact hW.1)
  exact (hNV (show (u, q) ∈ N ×ˢ V from ⟨hu, interior_subset hqV⟩)) hq

-- A varying family of loops on the rational parameter: scaling the arch t(1-t) by q
-- preserves both endpoints, but the midpoint records q/4.
example : ∃ F : C(ℚ, Path (0 : ℝ) 0), ∀ q : ℚ, ∀ t : I, F q t = q * (t : ℝ) * (1 - t) := by
  let H : C(ℚ × I, ℝ) := ⟨fun p ↦ (p.1 : ℝ) * (p.2 : ℝ) * (1 - p.2), by fun_prop⟩
  have h (q : ℚ) : H (q, 0) = 0 ∧ H (q, 1) = 0 := by simp [H]
  exact ⟨(Path.familyHomeomorph ℚ (0 : ℝ) 0).symm ⟨H, h⟩,
    fun q t ↦ Path.familyHomeomorph_symm_apply _ _ q t⟩

end MathlibExtTest.CompactOpenExponentialLaw
