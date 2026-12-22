/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Hausdorff

/-!
# The local intersection and continuous inclusion properties

For a correspondence `ψ : X → Set Y` between Hausdorff real topological vector spaces,
`continuousInclusionProperty ψ` gives the two predicates of He and Yannelis: the local
intersection property at a point, and the continuous inclusion property at a point.

## References

* [W. He and N. C. Yannelis, *Existence of Walrasian equilibria with discontinuous,
  non-ordered, interdependent and price-dependent preferences*
  (§2, Definition 1 and Remark 1, pp. 498–499)][heYannelis2016walrasian].
-/

@[expose] public section

namespace MathlibExt.Economics.ContinuousInclusionWanted

/-- **Local intersection property and continuous inclusion property.** Let `X`
and `Y` be Hausdorff topological vector spaces over `ℝ` and `ψ : X → Set Y` a
correspondence. Then `ψ` has the local intersection property at `x : X` when
there is an open set `O ∋ x` with `(⋂ z ∈ O, ψ z).Nonempty`, and `ψ` has the
continuous inclusion property at `x : X` when there are an open set `O ∋ x` and
a correspondence `F : ↥O → Set Y` with `(F z).Nonempty` and `F z ⊆ ψ z` for
every `z : ↥O`, such that the graph `{p : ↥O × Y | p.2 ∈ convexHull ℝ (F p.1)}`
of `z ↦ convexHull ℝ (F z)` is closed in `↥O × Y`.

Source: W. He and N. C. Yannelis, "Existence of Walrasian equilibria with
discontinuous, non-ordered, interdependent and price-dependent preferences",
Economic Theory 61(3):497–513, 2016, https://doi.org/10.1007/s00199-015-0875-x,
Section 2, the local intersection property and Definition 1 (pages 498–499). -/
def continuousInclusionProperty
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
    [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ X] [ContinuousSMul ℝ Y]
    [T2Space X] [T2Space Y]
    (ψ : X → Set Y) :
    { P : (X → Prop) × (X → Prop) //
      ∀ x : X,
        (P.1 x ↔ ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ (⋂ z ∈ O, ψ z).Nonempty) ∧
        (P.2 x ↔ ∃ (O : Set X) (F : ↥O → Set Y),
          IsOpen O ∧ x ∈ O ∧
          (∀ z : ↥O, (F z).Nonempty) ∧
          (∀ z : ↥O, F z ⊆ ψ ↑z) ∧
          IsClosed { p : ↥O × Y | p.2 ∈ convexHull ℝ (F p.1) }) } :=
  ⟨(fun x => ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ (⋂ z ∈ O, ψ z).Nonempty,
      fun x => ∃ (O : Set X) (F : ↥O → Set Y),
        IsOpen O ∧ x ∈ O ∧
        (∀ z : ↥O, (F z).Nonempty) ∧
        (∀ z : ↥O, F z ⊆ ψ ↑z) ∧
        IsClosed { p : ↥O × Y | p.2 ∈ convexHull ℝ (F p.1) }),
    fun _ => by
      -- The statement keeps these instance binders, though the definition itself needs only the
      -- topologies and the vector-space structure.
      have _ : IsTopologicalAddGroup X := inferInstance
      have _ : IsTopologicalAddGroup Y := inferInstance
      have _ : ContinuousSMul ℝ X := inferInstance
      have _ : ContinuousSMul ℝ Y := inferInstance
      have _ : T2Space X := inferInstance
      have _ : T2Space Y := inferInstance
      exact ⟨Iff.rfl, Iff.rfl⟩⟩

/-- **Continuous inclusion from local intersection.** Let `ψ : X → Set Y` be a correspondence
between Hausdorff real topological vector spaces. If some point of `Y` belongs to every `ψ z`
on an open neighborhood of `x`, then `ψ` has the continuous inclusion property at `x`: on an
open neighborhood `O` of `x` it admits a nonempty-valued subcorrespondence whose pointwise
convex hull has closed graph in `O × Y`.

Source: [W. He and N. C. Yannelis, *Existence of Walrasian equilibria with discontinuous,
non-ordered, interdependent and price-dependent preferences*
(§2, Remark 1, p. 499)][heYannelis2016walrasian]. -/
theorem continuousInclusion_of_localIntersection
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
    [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ X] [ContinuousSMul ℝ Y] [T2Space X] [T2Space Y]
    {ψ : X → Set Y} {x : X} (h : (continuousInclusionProperty ψ).1.1 x) :
    (continuousInclusionProperty ψ).1.2 x := by
  obtain ⟨hlocal, hincl⟩ := (continuousInclusionProperty ψ).2 x
  obtain ⟨O, hO, hx, y, hy⟩ := hlocal.mp h
  refine hincl.mpr ⟨O, fun _ => {y}, hO, hx, fun _ => Set.singleton_nonempty _, ?_, ?_⟩
  · exact fun z => Set.singleton_subset_iff.mpr (Set.mem_iInter₂.mp hy z.val z.property)
  · simp only [convexHull_singleton]
    exact isClosed_singleton.preimage continuous_snd

end MathlibExt.Economics.ContinuousInclusionWanted
