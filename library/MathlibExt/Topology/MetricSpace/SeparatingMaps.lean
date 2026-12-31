/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Total boundedness from separating maps

A map can distinguish points at a chosen resolution without distinguishing every
pair of distinct points. For each `ε > 0`, consider a map `P` from a metric space
`X` into a metric space `Y` and a threshold `δ > 0` such that
`dist (P x) (P y) < δ` implies `dist x y < ε` for every pair in `X`.

If such a map with totally bounded range exists at every resolution, then `X`
is totally bounded. The target space, map and threshold may all depend on `ε`.
The range may be infinite, and the map need not be continuous.

The paper uses finite covers by sets of bounded diameter. Its diameter bound
allows equality, whereas the distance test above is strict. The metric formulation
here uses finite covers by open balls.

## References

- [Harald Hanche-Olsen and Helge Holden, *The Kolmogorov–Riesz Compactness Theorem*,
  Expositiones Mathematicae 28 (2010), 385–394 (arXiv:0906.4883v2, §2,
  cover convention on p. 1 and Lemma 1 on p. 2)][hancheolsen2010kolmogorovriesz].
-/

namespace Metric

universe u v

/-- A metric space is totally bounded if, for each positive resolution `ε`, it admits a map
with totally bounded range such that image distances below some `δ > 0` force original
distances below `ε`. The metric target, map and threshold can all vary with `ε`.

Source: [H. Hanche-Olsen and H. Holden, *The Kolmogorov–Riesz compactness theorem*,
Expositiones Mathematicae 28 (2010), 385–394
(arXiv:0906.4883v2, §2, Lemma 1 on p. 2)][hancheolsen2010kolmogorovriesz]. -/
public theorem totallyBounded_of_separating_maps {X : Type u} [MetricSpace X]
    (h : ∀ ε > (0 : ℝ), ∃ (Y : Type v) (_ : MetricSpace Y) (P : X → Y) (δ : ℝ),
      0 < δ ∧ TotallyBounded (Set.range P) ∧
        ∀ x y, dist (P x) (P y) < δ → dist x y < ε) :
    TotallyBounded (Set.univ : Set X) := by
  refine totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨Y, _, P, δ, hδ, hP, hsep⟩ := h ε hε
  -- Centers in the range have preimages. Open balls give the strict inequality directly.
  have cover := finite_approx_of_totallyBounded hP δ hδ
  rw [← Set.image_univ, Set.exists_subset_image_finite_and
    (p := fun t => P '' Set.univ ⊆ ⋃ y ∈ t, ball y δ)] at cover
  obtain ⟨s, -, hs, hcover⟩ := cover
  refine ⟨s, hs, fun x hx => ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hd⟩ :=
    Set.mem_iUnion₂.mp (hcover (Set.mem_image_of_mem P hx))
  exact Set.mem_iUnion₂.mpr ⟨y, hy, mem_ball.mpr (hsep x y (mem_ball.mp hd))⟩

end Metric
