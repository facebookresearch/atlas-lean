/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.RectangularDeletion.Localization
import Mathlib.Tactic

/-!
# Path components after a rectangular deletion
-/

public noncomputable section
open Set Function
namespace Topology.RectangularDeletion

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
variable (A : ∀ i, Set (X i)) (x : ∀ i, X i)

private lemma path_whole {Y : Type*} [TopologicalSpace Y] {F : Set Y} {w : Y}
    (h : IsPathConnected F) (hw : w ∈ F) : pathComponentIn F w = F :=
  pathComponentIn_subset.antisymm (h.subset_pathComponentIn hw Subset.rfl)

/-- **Two active path components allow paths throughout the surviving product block.**
Fix a tuple outside a box in an arbitrary product of spaces. If in two distinct coordinates
its ambient path component contains a value outside the corresponding deleted set, its path
component in the complement is its full product of coordinate path components minus the box.
No local path-connectedness is assumed.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. -/
theorem path_two (hx : x ∉ univ.pi A)
    (two : ∃ i ∈ active (fun k => pathComponent (x k)) A,
      ∃ j ∈ active (fun k => pathComponent (x k)) A, i ≠ j) :
    pathComponentIn (univ.pi A)ᶜ x = (univ.pi fun i => pathComponent (x i)) \ univ.pi A := by
  rw [local_path, pathComponent_pi]; exact
    path_whole (path_connected (fun _ => isPathConnected_pathComponent) two)
      ⟨fun i _ => mem_pathComponent_self (x i), hx⟩

open Classical in
/-- **A single path escape coordinate reduces path components to that punctured factor.**
Suppose that in every coordinate other than $k$ the ambient path component of the marked value
lies wholly in the deleted set. Its path component outside the product box has the ambient
path components in the other coordinates, and at $k$ the path component in the complement of
the deleted set. This also gives the empty set when the tuple itself was deleted.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. -/
theorem path_one (k : ι) (only : ∀ j, j ≠ k → pathComponent (x j) ⊆ A j) :
    pathComponentIn (univ.pi A)ᶜ x = univ.pi (update (fun i => pathComponent (x i)) k
      (pathComponentIn (A k)ᶜ (x k))) := by
  let C (i : ι) := pathComponent (x i)
  rw [local_path, pathComponent_pi]; change pathComponentIn (univ.pi C \ univ.pi A) x = _
  rw [one_factor C A k only, relative_paths]
  congr 1; funext i; by_cases h : i = k
  · subst i; simp only [update_self]; exact (local_path (A k)ᶜ (x k)).symm
  · simp only [update_of_ne h]
    exact path_whole isPathConnected_pathComponent (mem_pathComponent_self _)

end Topology.RectangularDeletion
