/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.CompactNorming.Targets
import Mathlib.Tactic

/-!
# All continuous maps when one compact restriction suffices
-/

public noncomputable section
open Set Function Topology Filter Metric BoundedContinuousFunction
open scoped unitInterval BoundedContinuousFunction
namespace ContinuousMap.CompactNorming

variable {X Y : Type*} [TopologicalSpace X]

section
variable [TopologicalSpace Y] [T35Space Y]

lemma image_eq_range {K : Set X} (h : Covers K) (f : C(X, Y)) : f '' K = range f := by
  refine subset_antisymm (image_subset_range ..) (range_subset_iff.mpr ?_)
  intro x; obtain ⟨y,hy,e⟩ := h x; exact ⟨y,hy,fiber_value f.continuous e⟩

lemma compact_image {K : Set X} (ck : IsCompact K) (h : Covers K) (f : C(X, Y)) :
    IsCompact (range f) := image_eq_range h f ▸ ck.image f.continuous

end

variable [MetricSpace Y]

/-- **On a source with a compact norming set, forgetting boundedness is a homeomorphism.**
If a compact set meets all Stone–Čech fibers over the source, every continuous map into a
metric space has precisely the image of its restriction to that set. In particular every such
map is bounded. Forgetting boundedness is a homeomorphism onto the entire compact-open space.

Source: Derived in connection with the counterexample posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, 25.Lx, printed p. 137. -/
def full_chart {K : Set X} (ck : IsCompact K) (h : Covers K) : (X →ᵇ Y) ≃ₜ C(X, Y) := by
  let f := (BoundedContinuousFunction.toContinuousMap : (X →ᵇ Y) → C(X, Y))
  have onto : Surjective f := by
    intro g; exact ⟨⟨g,Metric.isBounded_range_iff.mp (compact_image ck h g).isBounded⟩,rfl⟩
  let e := Equiv.ofBijective f ⟨(embedding_of_cover ck h).injective,onto⟩
  exact e.toHomeomorphOfIsInducing (embedding_of_cover ck h).isInducing

lemma full_read {K : Set X} (ck : IsCompact K) (h : Covers K) (f : X →ᵇ Y) :
    full_chart ck h f = f.toContinuousMap := by rfl

lemma full_back {K : Set X} (ck : IsCompact K) (h : Covers K) (f : C(X, Y)) (x : X) :
    (full_chart ck h).symm f x = f x :=
  congrArg (fun g : C(X, Y) => g x) ((full_chart ck h).apply_symm_apply f)

lemma topology_eq_iff (X : Type*) [TopologicalSpace X] :
    (inferInstance : TopologicalSpace (X →ᵇ I)) = TopologicalSpace.induced
      BoundedContinuousFunction.toContinuousMap (inferInstance : TopologicalSpace C(X, I)) ↔
      ∃ K : Set X, IsCompact K ∧ stoneCechUnit '' K = univ := by
  rw [← (interval_test X).1]
  exact ⟨fun e => ⟨⟨e⟩,(pack X).symm.injective⟩,fun h => h.isInducing.eq_induced⟩

end ContinuousMap.CompactNorming
