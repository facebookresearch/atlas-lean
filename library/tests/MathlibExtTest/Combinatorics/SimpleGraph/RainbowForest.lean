/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.RainbowForest

namespace RainbowForestTest
open SimpleGraph SimpleGraph.RainbowForest

private abbrev K := (⊤ : SimpleGraph (Fin 4))
private def edge (a b : Fin 4) (ne : a ≠ b) : K.edgeSet := ⟨s(a, b), ne⟩
private abbrev x := edge 0 1 (by decide)
private abbrev y := edge 1 2 (by decide)
private abbrev z := edge 2 3 (by decide)

-- The cut into {0,1}, {2}, {3} has five crossing edges, all red (false). Deleting red
-- leaves three components. The blue edge and one red edge give an optimal two-component forest.
private def color (e : K.edgeSet) : Bool := decide (e = x)
private abbrev forest : Finset K.edgeSet := {x, y}
example : count ({x} : Finset K.edgeSet) = 3 ∧ count forest = 2 := by decide +kernel
example : maxDefect color = 2 := by decide +kernel
private theorem tight : checkPair color forest {false} = true := by decide +kernel
-- The exhaustive solver returns this tight pair.
example : (forest, {false}) ∈ certificates color := by
  rw [mem_certificates_iff]; exact tight
example : checkPair color forest ∅ = false ∧ checkPair color {x, y, z} {false} = false := by
  decide +kernel
example : ¬ ∃ F : Finset K.edgeSet, (spanning (F : Set K.edgeSet)).IsTree ∧
    (F : Set K.edgeSet).InjOn color := by
  rintro ⟨F, hF, inj⟩
  have lower := (checkPair_optimal color tight).2.1 F ⟨hF.isAcyclic, inj⟩
  have two : count forest = 2 := by decide +kernel
  have one : components (F : Set K.edgeSet) = 1 :=
    card_connectedComponent_eq_one_iff.mpr hF.connected
  rw [two, count_components, one] at lower; omega

-- Independently check the partition form: the three nonempty blocks see only one color.
private def part (a : Fin 4) : Fin 3 := ⟨a.val - 1, by omega⟩
private abbrev P := Setoid.ker part
private lemma crossingRed : crossing color P = {false} := by
  ext b; constructor
  · rintro ⟨a, d, e, cut, rfl⟩
    have rule : ∀ (a d : Fin 4) (e : K.Adj a d), part a ≠ part d →
        color ⟨s(a, d), e⟩ = false := by decide +kernel
    exact rule a d e cut
  · rintro rfl; exact ⟨0, 2, by decide, (by decide : part 0 ≠ part 2), by decide⟩
example : ¬ Nat.card (Quotient P) - 1 ≤ (crossing color P).ncard := by
  let f : Quotient P → Fin 3 := Quotient.lift part (fun _ _ h => h)
  have onto : Function.Surjective f := by
    intro b; obtain ⟨a, h⟩ := (by decide : ∀ i : Fin 3, ∃ j : Fin 4, part j = i) b
    exact ⟨Quotient.mk P a, h⟩
  have le := Nat.card_le_card_of_surjective f onto
  rw [Nat.card_fin] at le; rw [crossingRed, Set.ncard_singleton]; omega

-- Giving 12 a third color makes the displayed path a rainbow spanning tree. Four edges
-- of K₄ still share the default color: this is not a proper edge coloring.
private def three (e : K.edgeSet) : Fin 3 := if e = x then 1 else if e = y then 2 else 0
example : checkPair three {x, y, z} ∅ = true := by decide +kernel
example : (spanning (↑({x, y, z} : Finset K.edgeSet) : Set K.edgeSet)).IsTree := by
  have cert := (checkPair_optimal three (F := {x, y, z}) (S := ∅) (by decide +kernel)).1
  refine ⟨card_connectedComponent_eq_one_iff.mp ?_, cert.1⟩
  change components (↑({x, y, z} : Finset K.edgeSet) : Set K.edgeSet) = 1
  rw [← count_components]; decide +kernel

-- A forest with no edges retains every original vertex, not just endpoints of selected edges.
example : count (∅ : Finset K.edgeSet) = 4 := by decide +kernel
private abbrev void := (⊥ : SimpleGraph (Fin 0))
example : checkPair (fun _ : void.edgeSet => false) ∅ ∅ = true := by decide +kernel

-- The empty graph satisfies the partition inequalities but has no spanning tree.
-- This distinguishes the nonempty tree criterion from its empty-safe forest counterpart.
example : (∀ Q : Setoid (Fin 0), Nat.card (Quotient Q) - 1 ≤
    (crossing (fun _ : void.edgeSet => false) Q).ncard) ∧
    (∀ F : Finset void.edgeSet, ¬(spanning (F : Set void.edgeSet)).IsTree) := by
  constructor
  · intro Q
    let _ : IsEmpty (Quotient Q) := ⟨fun q => Quotient.inductionOn q (fun i => Fin.elim0 i)⟩
    simp
  · intro F h
    obtain ⟨v⟩ := h.connected.nonempty
    exact Fin.elim0 v

end RainbowForestTest
