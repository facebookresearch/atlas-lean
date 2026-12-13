/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.RectangularDeletion.Moves
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic

/-!
# Connected sheets in the complement of a box
-/

public section
open Set Function
namespace Topology.RectangularDeletion

variable {ι : Type*} {X : ι → Type*} {C A : ∀ i, Set (X i)}

private lemma sheet {p q : ∀ i, X i} (hp : p ∈ univ.pi C) (hq : q ∈ univ.pi C)
    (step : shared A p q) : ∃ F : ∀ i, Set (X i),
    (∀ i, F i = C i ∨ ∃ v, F i = {v}) ∧ p ∈ univ.pi F ∧ q ∈ univ.pi F ∧
      univ.pi F ⊆ univ.pi C \ univ.pi A := by
  classical
  obtain ⟨k, eq, out⟩ := step
  refine ⟨update C k {p k}, ?_, ?_, ?_, ?_⟩
  · intro i; by_cases h : i = k
    · subst i; exact Or.inr ⟨_, update_self ..⟩
    · exact Or.inl (update_of_ne h ..)
  · intro i _; by_cases h : i = k
    · subst i; simp
    · simpa [update_of_ne h] using hp i trivial
  · intro i _; by_cases h : i = k
    · subst i; simpa using eq.symm
    · simpa [update_of_ne h] using hq i trivial
  · intro z hz; have he : z k = p k := by simpa using hz k trivial
    refine ⟨fun i _ => ?_, fun h => out (he ▸ h k trivial)⟩
    by_cases h : i = k
    · subst i; simpa only [he] using hp k trivial
    · simpa [update_of_ne h] using hz i trivial

variable [∀ i, TopologicalSpace (X i)]

/-- **Two escape coordinates keep a rectangular deletion preconnected.**
In an arbitrary product of preconnected sets, delete the points lying in a prescribed set in
all coordinates. If two different factors contain a value outside the respective deleted set,
the surviving subspace is preconnected, with the ordinary product topology on the ambient space.

Source: Derived here from the binary connectedness problem in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. -/
theorem preconnected (hc : ∀ i, IsPreconnected (C i))
    (two : ∃ i ∈ active C A, ∃ j ∈ active C A, i ≠ j) :
    IsPreconnected (univ.pi C \ univ.pi A) := by
  apply isPreconnected_of_forall_pair; intro x hx y hy
  obtain ⟨p, hp, q, hq, s, t, u⟩ := three_moves C A two hx hy
  have part {v w} (hv : v ∈ univ.pi C) (hw : w ∈ univ.pi C) (e : shared A v w) :
      ∃ F ⊆ univ.pi C \ univ.pi A, v ∈ F ∧ w ∈ F ∧ IsPreconnected F := by
    obtain ⟨K, hK, hv, hw, sub⟩ := sheet hv hw e
    refine ⟨_, sub, hv, hw, isPreconnected_univ_pi fun i => ?_⟩
    rcases hK i with h | ⟨a, h⟩
    · rw [h]; exact hc i
    · rw [h]; exact isPreconnected_singleton
  obtain ⟨E, hE, hxE, hpE, ce⟩ := part hx.1 hp s
  obtain ⟨F, hF, hpF, hqF, cf⟩ := part hp hq t
  obtain ⟨G, hG, hqG, hyG, cg⟩ := part hq hy.1 u
  exact ⟨_, union_subset (union_subset hE hF) hG, Or.inl (Or.inl hxE), Or.inr hyG,
    (ce.union p hpE hpF cf).union q (Or.inr hqF) hqG cg⟩

/-- **Two escape coordinates preserve path connectedness after deleting a box.**
In an arbitrary product of path-connected sets, remove the points lying in every coordinate's
deleted set. If at least two distinct factors contain an outside value, the surviving subspace
is nonempty and path-connected in the ordinary product topology.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. -/
theorem path_connected (hc : ∀ i, IsPathConnected (C i))
    (two : ∃ i ∈ active C A, ∃ j ∈ active C A, i ≠ j) :
    IsPathConnected (univ.pi C \ univ.pi A) := by
  classical
  have two' := two
  obtain ⟨i, ⟨v, hv, out⟩, _⟩ := two'
  choose b hb using fun j => (hc j).nonempty
  have hb' : update b i v ∈ univ.pi C \ univ.pi A := by
    refine ⟨?_, fun h => out (by simpa using h i trivial)⟩
    have mem : b ∈ univ.pi C := fun j _ => hb j
    exact (update_mem_pi_iff_of_mem mem).mpr (fun _ => hv)
  refine ⟨_, hb', fun y hy => ?_⟩
  obtain ⟨p, hp, q, hq, s, t, u⟩ := three_moves C A two hb' hy
  have part {v w} (hv : v ∈ univ.pi C) (hw : w ∈ univ.pi C) (e : shared A v w) :
      JoinedIn (univ.pi C \ univ.pi A) v w := by
    obtain ⟨K, hK, hv, hw, sub⟩ := sheet hv hw e
    apply JoinedIn.mono _ sub; apply JoinedIn.pi; intro j
    have cp : IsPathConnected (K j) := by
      rcases hK j with h | ⟨a, h⟩
      · rw [h]; exact hc j
      · rw [h]; exact isPathConnected_singleton _
    exact cp.joinedIn _ (hv j trivial) _ (hw j trivial)
  exact ((part hb'.1 hp s).trans (part hp hq t)).trans (part hq hy.1 u)

end Topology.RectangularDeletion
