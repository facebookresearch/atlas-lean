/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-!
# Compact sets covering the real-functional image
-/

public noncomputable section
open Set Function Topology Filter Metric BoundedContinuousFunction
open scoped unitInterval BoundedContinuousFunction
namespace ContinuousMap.CompactNorming

variable {X : Type*} [TopologicalSpace X]

/-- Every point of `X` has the same image under the Stone–Čech unit as some point of `K`. -/
abbrev Covers (K : Set X) := ∀ x : X, ∃ y ∈ K, stoneCechUnit y = stoneCechUnit x

lemma fiber_value {Y : Type*} [TopologicalSpace Y] [T35Space Y] {f : X → Y} (hf : Continuous f)
    {x y : X} (e : stoneCechUnit x = stoneCechUnit y) : f x = f y := by
  apply (isEmbedding_stoneCechUnit (X := Y)).injective
  exact eq_if_stoneCechUnit_eq (f := stoneCechUnit ∘ f) (continuous_stoneCechUnit.comp hf) e

lemma shadow_full {K : Set X} (hK : IsCompact K) : Covers K ↔ stoneCechUnit '' K = univ := by
  constructor
  · intro h; apply eq_univ_of_univ_subset
    rw [← denseRange_stoneCechUnit.closure_eq]
    exact closure_minimal (range_subset_iff.mpr h) (hK.image continuous_stoneCechUnit).isClosed
  · intro e x; change stoneCechUnit x ∈ stoneCechUnit '' K; rw [e]; trivial

lemma bump {K : Set X} (hK : IsCompact K) {x : X} (hx : stoneCechUnit x ∉ stoneCechUnit '' K) :
    ∃ f : C(X, I), (∀ y ∈ K, f y = 0) ∧ f x = 1 := by
  obtain ⟨g,c,gx,gK⟩ := CompletelyRegularSpace.completely_regular (stoneCechUnit x)
    (stoneCechUnit '' K) (hK.image continuous_stoneCechUnit).isClosed hx
  let f : C(X, I) := ⟨unitInterval.symm ∘ g ∘ stoneCechUnit,
    unitInterval.continuous_symm.comp (c.comp continuous_stoneCechUnit)⟩
  refine ⟨f,?_,?_⟩
  · intro y hy; change unitInterval.symm (g _) = 0
    rw [gK (mem_image_of_mem _ hy)]; exact unitInterval.symm_one
  · change unitInterval.symm (g _) = 1; rw [gx]; exact unitInterval.symm_zero

/-- **A compact set covers the Stone–Čech image exactly when zero-on-set interval maps vanish.**
For an arbitrary source, a compact set meets every fiber of its Stone–Čech unit exactly when
no continuous interval-valued map can vanish on the set and take value one somewhere. When
it does meet every fiber, its image is the entire Stone–Čech compactification.

Source: Derived in connection with the counterexample posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, 25.Lx, printed p. 137. -/
theorem shadow_test {K : Set X} (hK : IsCompact K) :
    (Covers K ↔ ∀ f : C(X, I), (∀ y ∈ K, f y = 0) → ∀ x, f x ≠ 1) ∧
    (Covers K ↔ stoneCechUnit '' K = univ) := by
  refine ⟨⟨?_,?_⟩,shadow_full hK⟩
  · intro h f hz x; obtain ⟨y,hy,e⟩ := h x
    rw [← eq_if_stoneCechUnit_eq f.continuous e,hz y hy]; exact zero_ne_one
  · intro h x; by_contra miss; obtain ⟨f,hz,hx⟩ := bump hK miss; exact h f hz x hx

lemma t35_cover [T35Space X] {K : Set X} : Covers K ↔ K = univ := by
  constructor
  · intro h; apply eq_univ_of_forall; intro x; obtain ⟨y,hy,e⟩ := h x
    exact isEmbedding_stoneCechUnit.injective e ▸ hy
  · rintro rfl x; exact ⟨x,trivial,rfl⟩

end ContinuousMap.CompactNorming
