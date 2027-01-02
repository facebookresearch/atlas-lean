/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.RectangularDeletion.Components
public import MathlibExt.Topology.Connected.RectangularDeletion.Paths
import Mathlib.Tactic

/-!
# Coordinatewise tests for belonging to the same component after deletion
-/

public noncomputable section
open Set Function
namespace Topology.RectangularDeletion

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
variable (A : ∀ i, Set (X i)) (x y : ∀ i, X i)

-- A common pointwise form of the one- and two-coordinate formulas. The refined component
-- in the single coordinate must be contained in its ambient component.
omit [∀ i, TopologicalSpace (X i)] in
open Classical in
private lemma read_blocks (C D : ∀ i, Set (X i)) (K : Set (∀ i, X i)) (hx : x ∉ univ.pi A)
    (inside : ∀ i, x i ∈ C i) (sub : ∀ i, D i ⊆ C i) (outside : ∀ i, D i ⊆ (A i)ᶜ)
    (many : (∃ i ∈ active C A, ∃ j ∈ active C A, i ≠ j) → K = univ.pi C \ univ.pi A)
    (one : ∀ k, (∀ j, j ≠ k → C j ⊆ A j) → K = univ.pi (update C k (D k))) :
    y ∈ K ↔ y ∈ univ.pi C ∧ y ∉ univ.pi A ∧
      ∀ k, (∀ j, j ≠ k → C j ⊆ A j) → y k ∈ D k := by
  classical
  obtain ⟨i, hi⟩ := (outside_iff A).mp hx
  have ai : i ∈ active C A := ⟨x i, inside i, hi⟩
  by_cases h : ∃ j ∈ active C A, i ≠ j
  · obtain ⟨j, aj, ne⟩ := h; rw [many ⟨i, ai, j, aj, ne⟩]
    refine ⟨fun m => ⟨m.1, m.2, fun k only => ?_⟩, fun m => ⟨m.1, m.2.1⟩⟩
    have kill {l} (al : l ∈ active C A) (e : l ≠ k) : False := by
      obtain ⟨v, hv, out⟩ := al; exact out (only l e hv)
    by_cases e : i = k
    · exact (kill aj (e ▸ ne.symm)).elim
    · exact (kill ai e).elim
  · have only : ∀ j, j ≠ i → C j ⊆ A j := by
      intro j ne v hv; by_contra out; exact h ⟨j, ⟨v, hv, out⟩, ne.symm⟩
    rw [one i only]; constructor
    · intro m; have di : y i ∈ D i := by simpa using m i trivial
      have cy : y ∈ univ.pi C := by
        intro j _; by_cases e : j = i
        · subst j; exact sub i di
        · simpa [update_of_ne e] using m j trivial
      refine ⟨cy, ?_, fun k only' => ?_⟩
      · exact fun h => outside i di (h i trivial)
      · by_cases e : i = k
        · subst k; exact di
        · exact (hi (only' i e (inside i))).elim
    · rintro ⟨m, _, d⟩ j _; by_cases e : j = i
      · subst j; simpa using d i only
      · simpa [update_of_ne e] using m j trivial

/-- **Coordinate test for belonging to one connected component outside a product box.**
For tuples $x,y$ outside the box, first require $y_i$ to belong to the ambient component of
$x_i$ for every $i$. Whenever all coordinate components other than the one at $k$ lie in their
deleted sets, require also that $x_k,y_k$ belong to one component of the complementary set
in factor $k$. These tests together are necessary and sufficient.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. -/
theorem same_component (hx : x ∉ univ.pi A) : y ∈ connectedComponentIn (univ.pi A)ᶜ x ↔
    y ∈ univ.pi (fun i => connectedComponent (x i)) ∧ y ∉ univ.pi A ∧
      ∀ k, (∀ j, j ≠ k → connectedComponent (x j) ⊆ A j) →
        y k ∈ connectedComponentIn (A k)ᶜ (x k) := by
  apply read_blocks A x y _ _ _ hx (fun _ => mem_connectedComponent) _ _
    (component_two A x hx) (component_one A x)
  · intro i; simpa only [connectedComponentIn_univ] using
      connectedComponentIn_mono (x i) (subset_univ (A i)ᶜ)
  · exact fun i => connectedComponentIn_subset _ _

lemma same_path (hx : x ∉ univ.pi A) : JoinedIn (univ.pi A)ᶜ x y ↔
    y ∈ univ.pi (fun i => pathComponent (x i)) ∧ y ∉ univ.pi A ∧
      ∀ k, (∀ j, j ≠ k → pathComponent (x j) ⊆ A j) → y k ∈ pathComponentIn (A k)ᶜ (x k) := by
  exact read_blocks A x y (fun i => pathComponent (x i))
    (fun i => pathComponentIn (A i)ᶜ (x i)) _ hx (fun i => mem_pathComponent_self _)
    (fun _ _ h => h.joined)
    (fun _ => pathComponentIn_subset) (path_two A x hx) (path_one A x)

end Topology.RectangularDeletion
