/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.HeuchenneRoots
import Mathlib.Tactic.FinCases

open Digraph.LineRoot MetaMathlibExt Function

-- Two different intermediates connect the same ordered pair (0,3). They must be parallel
-- arcs in every root. The simple-root obstruction is independent of rectangle closure.
private abbrev diamond : Digraph (Fin 4) := Digraph.mk' fun i j =>
  decide ((i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 3))
private lemma rect : Rectangular diamond := by
  apply (recognition diamond).2.mpr; exact (check_spec diamond).1.mp (by decide +kernel)
example : check diamond = true ∧ checkSimple diamond = false ∧ (names diamond).card = 4 := by
  decide +kernel
example : ¬∃ (n : ℕ) (s t : Fin 4 → Fin n), Injective (fun a => (s a, t a)) ∧
    ∀ a b, diamond.Adj a b ↔ t a = s b := by
  rw [← checkSimple_spec]; decide +kernel
example : let G := minimumRoot diamond rect
          G.src 1 = G.src 2 ∧ G.tgt 1 = G.tgt 2 ∧ G.tgt 0 = G.src 1 ∧ G.tgt 2 = G.src 3 := by
  decide +kernel
example : (reconstruct diamond).isSome = true := by decide +kernel

-- Figure 9's other loop-free obstruction: only the equal-endpoint test at 0 fails.
private abbrev twoCycles : Digraph (Fin 3) := Digraph.mk' fun a b =>
  decide ((a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0))
example : check twoCycles = true ∧ checkSimple twoCycles = false ∧
    ∀ a b x y, a ≠ b → twoCycles.Adj a x → twoCycles.Adj x b →
      twoCycles.Adj a y → twoCycles.Adj y b → x = y := by decide +kernel

-- Arc identities need not coincide with the auxiliary data stored on those arcs.
example {V E L : Type*} (G : LabeledDigraph V E L) :
    Realizes (⟨fun e f => G.tgt e = G.src f⟩ : Digraph E) G := fun _ _ => Iff.rfl

-- Three arcs force the missing fourth (a loop). The least completion adds nothing else.
private abbrev missing : Digraph (Fin 3) := Digraph.mk' fun a b =>
  decide ((a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (a = 1 ∧ b = 2))
private abbrev filled : Digraph (Fin 3) := Digraph.mk' fun a b => decide (a < 2 ∧ 0 < b)
example : check missing = false ∧ checkSimple filled = true := by decide +kernel
example : completion missing = filled := by
  have least := least_completion missing
  have f : Rectangular filled :=
    (recognition filled).2.mpr ((check_spec filled).1.mp (by decide +kernel))
  have old : missing ≤ filled := by
    rintro a b h; fin_cases a <;> fin_cases b <;> first | exact h | decide
  apply le_antisymm (least.2 ⟨old, f⟩)
  have arc : ∀ a b, missing.Adj a b → (completion missing).Adj a b := fun _ _ p => least.1.1 p
  have extra : (completion missing).Adj 1 1 := least.1.2 (arc 1 2 (by decide))
    (arc 0 2 (by decide)) (arc 0 1 (by decide))
  intro i j h; fin_cases i <;> fin_cases j <;>
    first | exact extra | apply arc; decide | contradiction

-- Three isolated input labels: six independent endpoints in the fundamental root, but only
-- two vertices in the minimum multigraph root (three parallel arcs). A simple root still exists.
private abbrev empty3 : Digraph (Fin 3) := Digraph.mk' fun _ _ => false
example : checkSimple empty3 = true ∧ (names empty3).card = 2 := by decide +kernel
private def isolated : LabeledDigraph (Fin 3 ⊕ Fin 3) (Fin 3) Unit :=
  ⟨Sum.inl, Sum.inr, fun _ => ()⟩
private lemma fund : Fundamental isolated := by
  refine ⟨?_, fun a b eq _ => Sum.inl.inj eq, fun a b eq _ => Sum.inr.inj eq⟩
  rintro (a | b); exact Or.inl ⟨a, rfl⟩; exact Or.inr ⟨b, rfl⟩
example : Nat.card (Vertex empty3) = 6 := by
  have rep : Realizes empty3 isolated := fun a b => by simp [empty3, isolated]
  obtain ⟨e, _, _⟩ := unique_root empty3 rep fund
  rw [Nat.card_congr e, Nat.card_sum]; simp

-- Two loops on one root vertex give a complete two-label digraph, not a parallel-free root.
private abbrev full2 : Digraph (Fin 2) := Digraph.mk' fun _ _ => true
example : check full2 = true ∧ checkSimple full2 = false ∧ (names full2).card = 1 := by
  decide +kernel
private abbrev full1 : Digraph (Fin 1) := Digraph.mk' fun _ _ => true
example : checkSimple full1 = true ∧ (names full1).card = 1 := by decide +kernel
private abbrev void : Digraph (Fin 0) := Digraph.mk' fun _ _ => false
example : checkSimple void = true ∧ (names void).card = 0 := by decide +kernel
