/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.LightsOut

/-! Tests for singular press matrices, a disconnected graph, and the empty board. -/

namespace SimpleGraph.LightsOutTests

open Matrix

-- The two buttons on K₂ do exactly the same thing. Every quiet press pattern has
-- even overlap with a reachable target; in particular neither singleton is reachable.
private abbrev edge := (⊤ : SimpleGraph (Fin 2))
private def oneLamp : Fin 2 → ZMod 2 := fun i => if i = 0 then 1 else 0

example : edge.LightsReachable 0 1 := ⟨[0], by decide⟩
example : edge.LightsReachable 1 0 := ⟨[1], by decide⟩
example : ¬ edge.LightsReachable 0 oneLamp := by
  intro h
  have obstruction := (edge.lightsReachable_iff_quiet 0 oneLamp).mp h (fun _ => 1) (by decide)
  exact (by decide : ¬ (fun _ : Fin 2 => (1 : ZMod 2)) ⬝ᵥ (oneLamp - 0) = 0) obstruction

-- The literal set {0,1} witnesses the failure of the closed-neighborhood parity test.
example : (∀ v, Even ((Finset.univ : Finset (Fin 2)).filter (fun w => v = w ∨ edge.Adj v w)).card)
    ∧ ¬ Even ((Finset.univ : Finset (Fin 2)).filter (fun v => 0 ≠ oneLamp v)).card := by decide

-- One edge and an isolated vertex: that vertex must be pressed, and exactly one
-- endpoint of the edge is sufficient. The second example tests cancellation of repeats.
private def edgeAndIsolate : SimpleGraph (Fin 3) where
  Adj x y := x ≠ y ∧ x ≠ 2 ∧ y ≠ 2
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
private instance : DecidableRel edgeAndIsolate.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ x ≠ 2 ∧ y ≠ 2))

example : ([0, 2] : List (Fin 3)).Nodup ∧ [0, 2].foldl edgeAndIsolate.pressLight 0 = 1 := by decide
example : ([0, 0, 2] : List (Fin 3)).foldl edgeAndIsolate.pressLight 0 =
    edgeAndIsolate.pressLight 0 2 := by decide

-- With no lamps, the empty play turns on every lamp vacuously.
example : ∃ l : List (Fin 0), l.Nodup ∧ l.foldl (⊥ : SimpleGraph (Fin 0)).pressLight 0 = 1 :=
  (⊥ : SimpleGraph (Fin 0)).exists_nodup_presses_all_on

-- Symmetry matters: this matrix has identical rows (1,0), so its image consists
-- of constants, whereas its diagonal is (1,0).
private def asymmetric : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun _ j => if j = 0 then 1 else 0
example : ¬ ∃ p, asymmetric *ᵥ p = asymmetric.diag := by decide

-- The all-on result is finite-board mathematics: on infinitely many isolated vertices
-- a finite play cannot change the lamp of a vertex it never presses.
example : ¬ (⊥ : SimpleGraph ℕ).LightsReachable 0 1 := by
  rintro ⟨l, hit⟩
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset l.toFinset
  have unchanged (L : List ℕ) (s : ℕ → ZMod 2) (off : v ∉ L) :
      L.foldl (⊥ : SimpleGraph ℕ).pressLight s v = s v := by
    induction L generalizing s with
    | nil => rfl
    | cons x xs ih =>
      have ne : v ≠ x := fun eq => off (List.mem_cons.mpr (Or.inl eq))
      rw [List.foldl_cons, ih _ (fun h => off (List.mem_cons_of_mem _ h))]
      simp [pressLight, ne]
  have zero := unchanged l 0 (fun mem => hv (List.mem_toFinset.mpr mem))
  rw [hit] at zero; exact one_ne_zero (α := ZMod 2) zero

end SimpleGraph.LightsOutTests
