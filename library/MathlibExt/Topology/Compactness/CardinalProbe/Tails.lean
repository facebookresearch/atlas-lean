/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactness.CardinalProbe.Covers
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic

/-!
# Finite tags and their common limit point
-/

public noncomputable section
open Set Function Filter Topology TopologicalSpace Cardinal
open scoped Cardinal
namespace Topology.CardinalProbe

universe u v w

@[implicit_reducible]
def tailTopology (I : Type*) : TopologicalSpace (Option (Finset I)) :=
  nhdsAdjoint none (map some atTop)

variable {I : Type u}
attribute [local instance] tailTopology

abbrev tail (F : Finset I) : Set (Option (Finset I)) := {q | ∀ t, q = some t → F ⊆ t}

lemma tail_at (F : Finset I) : tail F ∈ 𝓝 (none : Option (Finset I)) := by
  rw [nhds_nhdsAdjoint_same]; refine ⟨by simp [tail], ?_⟩
  exact mem_atTop_sets.mpr ⟨F, fun i hi => by simpa [tail] using hi⟩

lemma at_limit : (𝓝 (none : Option (Finset I))).HasBasis (fun _ : Finset I => True) tail := by
  constructor; intro U; constructor
  · rw [nhds_nhdsAdjoint_same]; intro h
    obtain ⟨F, hF⟩ := mem_atTop_sets.mp h.2
    refine ⟨F, trivial, ?_⟩; rintro (_|t) ht
    · exact h.1
    · exact hF t (ht t rfl)
  · rintro ⟨F, _, sub⟩; exact mem_of_superset (tail_at F) sub

lemma at_tag (F : Finset I) : 𝓝 (some F) = pure (some F) := nhds_nhdsAdjoint_of_ne _ (by simp)
lemma tag_limit : Tendsto (some : Finset I → Option (Finset I)) atTop (𝓝 none) := by
  rw [nhds_nhdsAdjoint_same]; exact le_sup_right

lemma probe_cardinality [Infinite I] : #(Option (Finset I)) = #I := by
  rw [mk_option, mk_finset_of_infinite, mk_add_one_eq]

lemma local_size [Infinite I] : LocalSize (#I) (Option (Finset I)) := by
  rintro (_|F)
  · exact ⟨Finset I, (mk_finset_of_infinite I).le, tail, at_limit⟩
  · refine ⟨Finset I, (mk_finset_of_infinite I).le, fun _ => {some F}, ?_⟩
    rw [at_tag]; constructor; intro A; simp [singleton_subset_iff]

/-- **The finite-subset probe is Hausdorff and has exactly one nonisolated point.**
Here $P_I$ is the set of finite subsets of $I$ together with one extra point $\infty$; every
finite subset is an isolated point, and the neighborhoods of $\infty$ are exactly the sets
that contain $\infty$ and, for some finite $F\subseteq I$, every finite $G\supseteq F$.
For infinite $I$, the space $P_I$ is Hausdorff, and a point of $P_I$ is isolated (its
singleton is open) if and only if it is not $\infty$.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, 20.18–20.19, printed p. 109, for context on closed projections with a compact factor.
The cardinal test here is derived. -/
theorem probe_points [Infinite I] : T2Space (Option (Finset I)) ∧
    ∀ q : Option (Finset I), IsOpen {q} ↔ q ≠ none := by
  classical
  have op (F : Finset I) : IsOpen ({some F} : Set (Option (Finset I))) :=
    isOpen_singleton_nhdsAdjoint _ (by simp)
  have sep (F : Finset I) : ∃ U ∈ 𝓝 (none : Option (Finset I)), some F ∉ U := by
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset F
    exact ⟨tail {i}, tail_at _, fun h => hi (Finset.singleton_subset_iff.mp (h F rfl))⟩
  constructor
  · apply t2Space_iff_disjoint_nhds.mpr; intro a b ne
    cases a with
    | none =>
      cases b with
      | none => exact (ne rfl).elim
      | some F =>
        obtain ⟨U, hU, n⟩ := sep F
        rw [at_tag]
        exact Filter.disjoint_iff.mpr ⟨U, hU, {some F}, rfl, Set.disjoint_singleton_right.mpr n⟩
    | some F =>
      cases b with
      | none =>
        obtain ⟨U, hU, n⟩ := sep F
        rw [at_tag]; symm
        exact Filter.disjoint_iff.mpr ⟨U, hU, {some F}, rfl, Set.disjoint_singleton_right.mpr n⟩
      | some E => rw [at_tag, at_tag]; simpa using ne
  · rintro (_|F)
    · simp only [ne_eq, not_true_eq_false, iff_false]; intro h
      obtain ⟨F, _, sub⟩ := at_limit.mem_iff.mp (h.mem_nhds rfl)
      have bad := sub (show some F ∈ tail F by simp [tail]); change some F = none at bad; cases bad
    · simp [op]

end Topology.CardinalProbe
