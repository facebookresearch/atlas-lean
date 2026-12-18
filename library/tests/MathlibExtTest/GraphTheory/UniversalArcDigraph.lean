/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.UniversalArcDigraph
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the universal biregular-edge digraph

A two-element factor gives an arc-transitive but nonuniversal graph. In degree four an
automorphism can change the second of two consecutive steps while fixing the first pointwise.
-/

namespace MathlibExtTest.GraphTheory.UniversalArcDigraph

open MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted
open MathlibExt.Combinatorics.BiregularEdgeDigraph Monoid Monoid.CoprodI

-- An isolated vertex and a sink do not separate arcs that already have a common head.
example : IsUniversal (⟨fun x y : Fin 4 ↦ x.val < 2 ∧ y = 2⟩ : Digraph (Fin 4)) := by
  apply universal_iff_common_successors _ |>.mpr
  rintro x y ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩
  exact .single ⟨2, ⟨hx, rfl⟩, ⟨hy, rfl⟩⟩

private abbrev Small (i : Bool) := Multiplicative (ZMod (if i then 3 else 2))

-- The two-by-three factors give degree two. This preserves high arc transitivity, but not
-- universal alternating reachability: the smaller factor has only one nonidentity letter.
example : IsHighlyArcTransitive (digraph Small) ∧ ¬ IsUniversal (digraph Small) ∧
    ∀ x, {y | (digraph Small).Adj x y}.ncard = 2 ∧ {y | (digraph Small).Adj y x}.ncard = 2 := by
  let _ (i : Bool) : Nontrivial (Small i) := by
    cases i <;> exact ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  let _ (i : Bool) : Fintype (Small i) := by cases i <;> infer_instance
  refine ⟨highlyArcTransitive Small, ?_, ?_⟩
  · intro h
    have spare := (universal_iff_spare Small).mp h false
    exact (by decide : ¬ ∀ t : Multiplicative (ZMod 2), ∃ p, p ≠ 1 ∧ p ≠ t) spare
  · intro x
    have two : Fintype.card (Small false) = 2 :=
      (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 2)
    have three : Fintype.card (Small true) = 3 :=
      (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 3)
    simpa only [Nat.card_eq_fintype_card, two, three] using ((degrees Small x).2.2)

private abbrev Three (_ : Bool) := Multiplicative (ZMod 3)
private def step (b : Three true) : CoprodI Three :=
  of b * of (i := false) (Multiplicative.ofAdd (1 : ZMod 3))

private def path (b : Three true) : ℕ → CoprodI Three
  | 0 => 1
  | 1 => step (Multiplicative.ofAdd 1)
  | _ + 2 => step b * step (Multiplicative.ofAdd 1)

private theorem path_ok (b : Three true) (hb : b ≠ 1) : IsSArc (digraph Three) 2 (path b) := by
  have edges (i : ℕ) (hi : i < 2) : (digraph Three).Adj (path b i) (path b (i + 1)) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, by decide, by decide,
        by simp [path, step]⟩
    · exact ⟨Multiplicative.ofAdd 1, b, by decide, hb, mul_assoc ..⟩
  refine ⟨edges, ?_⟩
  intro i hi
  have eq : i = 0 := by omega
  subst i; exact ((walk_length Three 2 _ edges).2 (by decide)).symm

-- A left step becomes a right Cayley step after inversion, including away from the identity.
example (x : CoprodI Three) :
    (MetaMathlibExt.directedCayleyGraph
      {g : CoprodI Three | ∃ (a : Three false) (b : Three true),
        a ≠ 1 ∧ b ≠ 1 ∧ g = of a * of b}).Adj
      x⁻¹ ((step (Multiplicative.ofAdd 2)) * x)⁻¹ := by
  apply (cayley_iff Three _ _).mp
  exact ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, by decide, by decide, mul_assoc ..⟩

-- Match two 2-arcs, fixing both vertices on the common first arc. The last vertex changes.
example : let a := step (Multiplicative.ofAdd (1 : ZMod 3))
    let t := step (Multiplicative.ofAdd (2 : ZMod 3))
    ∃ σ : Equiv.Perm (CoprodI Three), IsAutomorphism (digraph Three) σ ∧
      σ 1 = 1 ∧ σ a = a ∧ σ (a * a) = t * a ∧ σ (a * a) ≠ a * a := by
  intro a t
  obtain ⟨σ, aut, acts⟩ := highlyArcTransitive Three 2 _ _
    (path_ok (Multiplicative.ofAdd 1) (by decide)) (path_ok (Multiplicative.ofAdd 2) (by decide))
  have last : σ (a * a) = t * a := acts 2 le_rfl
  refine ⟨σ, aut, acts 0 (by decide), acts 1 (by decide), last, ?_⟩
  rw [last]; intro same
  have eq := mul_right_cancel same
  have letters := (of_injective (M := Three) true) (mul_right_cancel eq)
  exact (by decide : Multiplicative.ofAdd (2 : ZMod 3) ≠ Multiplicative.ofAdd 1) letters

-- With both factors of order three, even these prescribed arcs at different tails lie on
-- an alternating walk. The target is a translate of the first arc, not just any incident arc.
example : let a : CoprodI Three := of (i := false) (Multiplicative.ofAdd (1 : ZMod 3))
    let t := step (Multiplicative.ofAdd (1 : ZMod 3))
    ∃ s w b, IsAlternatingWalk (digraph Three) s w b ∧ alternatingArc w b 0 = (1, t) ∧
      alternatingArc w b (s - 1) = (a, t * a) := by
  intro a t
  have room : ∀ (i : Bool) (c : Three i), ∃ k : Three i, k ≠ 1 ∧ k ≠ c := by decide
  have univ := (universal_iff_spare Three).mpr room
  have arc (x : CoprodI Three) : (digraph Three).Adj x (t * x) :=
    ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, by decide, by decide, mul_assoc ..⟩
  exact univ (1, t) (a, t * a) (by simpa using arc 1) (arc a)

-- With a trivial first factor there are no arcs. Universality is then vacuous, explaining
-- why the existence statement separately rules out isolated vertices.
example : let F := fun _ : Bool ↦ Multiplicative (ZMod 1)
    IsUniversal (digraph F) ∧ ∀ x y, ¬ (digraph F).Adj x y := by
  intro F
  have none (x y : CoprodI F) : ¬ (digraph F).Adj x y := by
    rintro ⟨a, _, ha, _, _⟩
    exact ha ((by decide : ∀ k : Multiplicative (ZMod 1), k = 1) a)
  exact ⟨fun _ _ edge _ ↦ (none _ _ edge).elim, none⟩

-- The order two in the degree-two test is not an obstruction to degree six: choose factors
-- of orders three and four, so the two nonidentity choices are counted independently.
example : ∃ (V : Type) (D : Digraph V), Infinite V ∧ IsUniversal D ∧
    ∀ x, {y | D.Adj x y}.ncard = 6 ∧ {y | D.Adj y x}.ncard = 6 := by
  obtain ⟨V, D, inf, _, deg, _, univ⟩ := exists_of_factors 2 3 le_rfl (by decide)
  exact ⟨V, D, inf, univ, fun x ↦ (deg x).2.2⟩

end MathlibExtTest.GraphTheory.UniversalArcDigraph
