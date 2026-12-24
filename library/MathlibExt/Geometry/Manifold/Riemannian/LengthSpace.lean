/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import MathlibExt.Topology.MetricSpace.LengthSpace

/-!
# Riemannian manifolds are length spaces

The distance of a Riemannian manifold is defined with the integral of the speed of `C^1` paths,
and the length metric of a metric space with the total variation of continuous paths. This file
relates them.

## Main results

* `Manifold.isLengthSpace`: a manifold whose distance is the Riemannian distance is a length space.
-/

public section

open Set Bundle
open scoped Manifold ENNReal

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- The total variation of a `C^1` path is at most the integral of its speed. -/
private theorem eVariationOn_le_pathELength {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    eVariationOn γ (Icc a b) ≤ pathELength I γ a b := by
  refine iSup_le fun p ↦ ?_
  obtain ⟨n, u, hu, us⟩ := p
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) ≤
      pathELength I γ (u 0) (u n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← pathELength_add (hu (Nat.zero_le n)) (hu n.le_succ)]
      gcongr
      rw [edist_comm, IsRiemannianManifold.out (I := I)]
      exact riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc (us n).1 (us (n + 1)).2)) rfl rfl (hu n.le_succ)
  exact (key n).trans (pathELength_mono (us 0).1 (us n).2)

include I in
/-- **Riemannian manifolds are length spaces.** Let $M$ be a manifold, possibly with boundary or
corners, modelled on a real normed space, with an inner product on each tangent space, and suppose
that the (extended) distance of $M$ is its Riemannian distance: $d(x, y)$ is the infimum of
$\int_0^1 \|\gamma'(t)\|\,dt$ over the $C^1$ paths $\gamma$ from $x$ to $y$. Then $M$ is a length
space: $d(x, y)$ is also the infimum of the total variations of the continuous paths from $x$ to
$y$. -/
theorem isLengthSpace : Metric.IsLengthSpace M := by
  refine Metric.isLengthSpace_iff_le.2 fun x y ↦ le_of_forall_gt fun r hr ↦ ?_
  rw [IsRiemannianManifold.out (I := I) x y] at hr
  obtain ⟨γ, h0, h1, hγ, hlen, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  let p : Path x y :=
    { toFun := fun t ↦ γ t
      continuous_toFun := hγ.continuous.comp continuous_subtype_val
      source' := by simpa using h0
      target' := by simpa using h1 }
  calc Metric.inducedLengthEdist x y ≤ eVariationOn p univ :=
        Metric.inducedLengthEdist_le_eVariationOn p
    _ ≤ eVariationOn γ (Icc 0 1) :=
        eVariationOn.comp_le_of_monotoneOn γ (fun t : unitInterval ↦ (t : ℝ))
          (fun _ _ _ _ h ↦ h) fun t _ ↦ t.2
    _ ≤ pathELength I γ 0 1 := eVariationOn_le_pathELength I hγ.contMDiffOn
    _ < r := hlen

end Manifold
