/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Manifold.SphereSimplicity.NearLift

/-! # The one-dimensional case with the identity chart -/

open MathlibExt.Topology.Manifold.SphereSimplicity Set Filter Topology

private abbrev Line := (Fin 0 → ℝ) × ℝ

example (h : ℝ → Line ≃ₜ Line) (h₀ : h 0 = 1)
    (hc : Continuous (fun z : ℝ × Line => h z.1 z.2))
    (hi : Continuous (fun z : ℝ × Line => (h z.1).symm z.2)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ e : Line ≃ₜ Line, e 0 = h t 0 := by
  have hk : IsCompact (({0} : Set (Fin 0 → ℝ)) ×ˢ Icc (-12 : ℝ) 12) :=
    isCompact_singleton.prod isCompact_Icc
  have hp := (Homeomorph.refl Line).isLocalHomeomorph
  filter_upwards [lift_collar hp hk
    (fun x hx => ⟨IsometryEquiv.refl _, ⟨Subsingleton.elim _ _, abs_le.mp hx⟩, fun _ => rfl⟩)
    0 h h₀ hc hi (show (0 : ℝ) < 1 by grind)] with t ⟨e, _, he⟩
  exact ⟨e, (he 0 (by change |(0 : ℝ)| ≤ 1 / 10; grind)).2⟩
