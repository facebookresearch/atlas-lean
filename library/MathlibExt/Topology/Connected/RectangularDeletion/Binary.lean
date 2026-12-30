/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic

/-!
# The complement of a rectangle in an ordinary binary product
-/

public section
open Set
namespace Topology.RectangularDeletion

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

-- From a corner with both coordinates outside, two coordinate slices suffice. These are whole
-- coordinate copies of the factors, not assertions about convexity or straight paths.
omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma cross {a : X} {b : Y} (ha : a ∉ A) (hb : b ∉ B) {p : X × Y}
    (hp : p ∉ A ×ˢ B) (P : Set (X × Y) → Prop)
    (row : ∀ y, P (univ ×ˢ {y})) (col : ∀ x, P ({x} ×ˢ univ))
    (glue : ∀ S T, (S ∩ T).Nonempty → P S → P T → P (S ∪ T)) :
    ∃ S ⊆ (A ×ˢ B)ᶜ, (a, b) ∈ S ∧ p ∈ S ∧ P S := by
  have hrow (y : Y) (hy : y ∉ B) : univ ×ˢ {y} ⊆ (A ×ˢ B)ᶜ := by
    rintro ⟨x, z⟩ ⟨_, rfl : z = y⟩ h; exact hy h.2
  have hcol (x : X) (hx : x ∉ A) : {x} ×ˢ univ ⊆ (A ×ˢ B)ᶜ := by
    rintro ⟨z, y⟩ ⟨rfl : z = x, _⟩ h; exact hx h.1
  by_cases h : p.1 ∈ A
  · have h' : p.2 ∉ B := fun e => hp ⟨h, e⟩
    exact ⟨_, union_subset (hcol a ha) (hrow p.2 h'), Or.inl ⟨rfl, trivial⟩,
      Or.inr ⟨trivial, rfl⟩, glue _ _ ⟨(a, p.2), ⟨rfl, trivial⟩, trivial, rfl⟩ (col _) (row _)⟩
  · exact ⟨_, union_subset (hrow b hb) (hcol p.1 h), Or.inl ⟨trivial, rfl⟩,
      Or.inr ⟨rfl, trivial⟩, glue _ _ ⟨(p.1, b), ⟨trivial, rfl⟩, rfl, trivial⟩ (row _) (col _)⟩

/-- **Deleting a product of two proper subsets from connected factors leaves a connected set.**
For connected spaces $X,Y$ and proper subsets $A\subsetneq X$, $B\subsetneq Y$, the complement
of $A\times B$ in $X\times Y$ is connected. Neither deleted subset need be closed.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. -/
theorem binary [ConnectedSpace X] [ConnectedSpace Y] (hA : A ⊂ univ) (hB : B ⊂ univ) :
    IsConnected (A ×ˢ B)ᶜ := by
  obtain ⟨a, ha⟩ := ssubset_univ_iff_nonempty_compl.mp hA
  obtain ⟨b, hb⟩ := ssubset_univ_iff_nonempty_compl.mp hB
  refine ⟨⟨(a, b), fun h => ha h.1⟩, isPreconnected_of_forall (a, b) fun _ hp => ?_⟩
  exact cross ha hb hp _ (fun _ => isPreconnected_univ.prod isPreconnected_singleton)
    (fun _ => isPreconnected_singleton.prod isPreconnected_univ)
    (fun _ _ ne hs ht => hs.union' ne ht)

lemma binary_path [PathConnectedSpace X] [PathConnectedSpace Y] (hA : A ⊂ univ) (hB : B ⊂ univ) :
    IsPathConnected (A ×ˢ B)ᶜ := by
  obtain ⟨a, ha⟩ := ssubset_univ_iff_nonempty_compl.mp hA
  obtain ⟨b, hb⟩ := ssubset_univ_iff_nonempty_compl.mp hB
  refine ⟨(a, b), fun h => ha h.1, fun z hz => ?_⟩
  obtain ⟨S, sub, hp, hq, cp⟩ := cross ha hb hz IsPathConnected
    (fun y => isPathConnected_univ.prod (isPathConnected_singleton y))
    (fun x => (isPathConnected_singleton x).prod isPathConnected_univ)
    (fun _ _ ne hs ht => hs.union ht ne)
  exact (cp.joinedIn _ hp _ hq).mono sub

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma images (hA : A ⊂ univ) (hB : B ⊂ univ) :
    Prod.fst '' (A ×ˢ B)ᶜ = univ ∧ Prod.snd '' (A ×ˢ B)ᶜ = univ := by
  obtain ⟨a, ha⟩ := ssubset_univ_iff_nonempty_compl.mp hA
  obtain ⟨b, hb⟩ := ssubset_univ_iff_nonempty_compl.mp hB
  exact ⟨eq_univ_iff_forall.mpr fun x => ⟨(x, b), fun h => hb h.2, rfl⟩,
    eq_univ_iff_forall.mpr fun y => ⟨(a, y), fun h => ha h.1, rfl⟩⟩

/-- **A proper rectangular deletion detects connectedness in both factors.**
If $A,B$ are proper, their product complement is connected exactly when both factors are
connected. Likewise it is path-connected exactly when both factors are path-connected.

Source: The binary connectedness implication from factors to complement is posed as an exercise in
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. The converse and both path implications are derived here. -/
theorem binary_iff (hA : A ⊂ univ) (hB : B ⊂ univ) :
    (IsConnected (A ×ˢ B)ᶜ ↔ ConnectedSpace X ∧ ConnectedSpace Y) ∧
    (IsPathConnected (A ×ˢ B)ᶜ ↔ PathConnectedSpace X ∧ PathConnectedSpace Y) := by
  obtain ⟨fst, snd⟩ := images hA hB
  constructor
  · constructor
    · intro h; exact ⟨connectedSpace_iff_univ.mpr (fst ▸ h.image _ continuous_fst.continuousOn),
        connectedSpace_iff_univ.mpr (snd ▸ h.image _ continuous_snd.continuousOn)⟩
    · rintro ⟨_, _⟩; exact binary hA hB
  · constructor
    · intro h; exact ⟨pathConnectedSpace_iff_univ.mpr (fst ▸ h.image continuous_fst),
        pathConnectedSpace_iff_univ.mpr (snd ▸ h.image continuous_snd)⟩
    · rintro ⟨_, _⟩; exact binary_path hA hB

end Topology.RectangularDeletion
