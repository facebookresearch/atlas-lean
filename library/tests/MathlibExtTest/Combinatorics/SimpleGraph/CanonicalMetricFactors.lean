/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.CanonicalMetricFactors

open SimpleGraph SimpleGraph.MetricFactors

-- A triangle on 0,1,2 with a pendant edge 0--3. Its canonical factors are K₃ and K₂;
-- the four vertices do not occupy the whole six-vertex product.
private def G : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ (x = 0 ∨ y = 0 ∨ (x < 3 ∧ y < 3))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
private instance : DecidableRel G.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (x = 0 ∨ y = 0 ∨ (x < 3 ∧ y < 3))))
private def d (x y : Fin 4) : ℕ := if x = y then 0 else if G.Adj x y then 1 else 2
private theorem d_spec (x y : Fin 4) : d x y = G.dist x y := by
  rw [← SimpleGraph.BlockMetric.distance_eq]; revert x y; decide +kernel
private def label (e : G.Dart) : Bool := decide (e.fst = 3 ∨ e.snd = 3)
private def rep : Bool → G.Dart
  | false => ⟨(0, 1), by decide⟩
  | true => ⟨(0, 3), by decide⟩
private def depth (e : G.Dart) := if e = rep (label e) then 0 else 1
private lemma valid : checkClasses G d label rep depth = true := by decide +kernel
-- A one-label certificate cannot connect the pendant darts to a triangle representative.
example : checkClasses G d (fun _ => ()) (fun _ => rep false)
    (fun e => if e = rep false then 0 else 1) = false := by decide +kernel

private lemma strip (b : Bool) : eraseLabel G label b = without G (axis G (rep b)) :=
  erase_spec G d d_spec label rep depth valid b

example : Nat.card (Axis G) = 2 := by
  rw [← Nat.card_congr (certifiedEquiv G d d_spec label rep depth valid), Nat.card_eq_fintype_card]
  decide +kernel

example : Nat.card (without G (axis G (rep false))).ConnectedComponent = 3 ∧
    Nat.card (without G (axis G (rep true))).ConnectedComponent = 2 := by
  simp only [← factorOrder_spec G d d_spec label rep depth valid]; decide +kernel

example (b : Bool) : factor G (axis G (rep b)) = ⊤ := by
  rw [factor_complete_iff, ← strip]; revert b; decide +kernel

example : ¬∃ x, coord G (axis G (rep true)) x = coord G (axis G (rep true)) 3 ∧
    coord G (axis G (rep false)) x = coord G (axis G (rep false)) 2 := by
  simp only [coord_eq_iff, ← strip]; decide +kernel

-- In K₂,₃ the raw relation is not transitive. Its closure still identifies the two
-- edges at 0 here: the edge from 1 to 4 connects them in the relation on darts.
private def B : SimpleGraph (Fin 5) where
  Adj x y := (x < 2 ∧ 2 ≤ y) ∨ (y < 2 ∧ 2 ≤ x)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩
private instance : DecidableRel B.Adj := fun x y => inferInstanceAs
  (Decidable ((x < 2 ∧ 2 ≤ y) ∨ (y < 2 ∧ 2 ≤ x)))
private def a : B.Dart := ⟨(0, 2), by decide⟩
private def b : B.Dart := ⟨(1, 4), by decide⟩
private def c : B.Dart := ⟨(0, 3), by decide⟩
example : Theta B a b ∧ Theta B b c ∧ ¬Theta B a c ∧ axis B a = axis B c := by
  have t : Theta B a b ∧ Theta B b c ∧ ¬Theta B a c := by
    simp only [Theta, SimpleGraph.crossedDistances, ← SimpleGraph.BlockMetric.distance_eq]; decide +kernel
  exact ⟨t.1, t.2.1, t.2.2, (axis_eq_iff ..).mpr (.trans _ _ _ (.rel _ _ t.1) (.rel _ _ t.2.1))⟩
