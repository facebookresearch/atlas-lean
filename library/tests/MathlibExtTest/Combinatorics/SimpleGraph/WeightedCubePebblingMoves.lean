/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.WeightedCubePebblingMoves
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

open SimpleGraph.CubePebbling Relation Function Finset

private abbrev square := Fin 2 → Bool
private def base : square := fun _ => false
private def goalCorner : square := fun _ => true
private def u : square := ![true, false]
private def v : square := ![false, true]
private def cost : Fin 2 → ℕ := ![3, 2]

-- Unsorted costs; two pebbles at a prescribed corner need exactly 12 in the
-- worst case. A stack of 11 opposite already fails with unrestricted moves.
example : (∀ P : Multiset square, P.card = 12 → ∃ R,
      ReflTransGen (Move cost goalCorner) P (R + Multiset.replicate 2 goalCorner)) ∧
    ¬∃ R, ReflTransGen (FreeMove cost) (Multiset.replicate 11 base)
      (R + Multiset.replicate 2 goalCorner) := by
  constructor
  · exact ((sharp_threshold cost goalCorner (by decide) 2 12).1).mpr (by decide +kernel)
  · rw [stack_demand_iff cost (by decide)]; decide +kernel

-- Mixed requests are simultaneous. One pebble at each neighbor and one at
-- the opposite corner costs 3+2+6=11; spending the same stock twice is forbidden.
example (N : ℕ) : (∃ R, ReflTransGen (FreeMove cost) (Multiset.replicate N base)
    (R + {u, v, goalCorner})) ↔ 11 ≤ N := by
  rw [stack_demand_iff cost (by decide)]; rfl

-- An actual legal sequence: the two pebbles at u cover its final coordinate,
-- and the three at v cover theirs. Neither source alone supplies two targets.
example : let P := Multiset.replicate 2 u + Multiset.replicate 3 v
    ReflTransGen (Move cost goalCorner) P (Multiset.replicate 2 goalCorner) := by
  let mid : Multiset square := Multiset.replicate 3 v + {goalCorner}
  have p : Move cost goalCorner (Multiset.replicate 2 u + Multiset.replicate 3 v) mid := by
    refine ⟨1, u, Multiset.replicate 3 v, by decide, by rw [add_comm]; rfl, ?_⟩
    have eq : update u 1 (goalCorner 1) = goalCorner := by decide
    simp [mid, eq]
  have q : Move cost goalCorner mid (Multiset.replicate 2 goalCorner) := by
    refine ⟨0, v,{goalCorner}, by decide, add_comm .., ?_⟩
    have eq : update v 0 (goalCorner 0) = goalCorner := by decide
    rw [eq]; rfl
  exact (ReflTransGen.single p).tail q

-- All corner-potential inequalities can hold on a split placement without a
-- solution. In the ordinary square both occupied piles are singletons: no move.
example : (∀ s : square, transferCost (fun _ => 2) s goalCorner ≤
      (({u, v} : Multiset square).map (transferCost (fun _ => 2) s)).sum) ∧
    ¬∃ R, ReflTransGen (FreeMove (I := Fin 2) (fun _ => 2)) {u, v} (R + {goalCorner}) := by
  refine ⟨by decide +kernel, ?_⟩
  have stuck (Q : Multiset square) : ¬FreeMove (fun _ => 2) {u, v} Q := by
    rintro ⟨_, i, w, R, _, eq, _⟩
    have small := (by decide +kernel : ∀ w : square, ({u, v} : Multiset square).count w ≤ 1) w
    rw [eq, Multiset.count_add, Multiset.count_replicate_self] at small
    change R.count w + 2 ≤ 1 at small; omega
  rintro ⟨R, path⟩; have eq := (reflTransGen_iff_eq stuck).mp path
  have member : goalCorner ∈ ({u, v} : Multiset square) :=
    eq ▸ Multiset.mem_add.mpr (.inr (by simp))
  exact (by decide : goalCorner ∉ ({u, v} : Multiset square)) member

-- A 4-by-3 grid has side edge-lengths 3 and 2, not 4 and 3. Costs 2 and 3
-- give 72 for one pebble, 144 for two, including interior targets.
example : let n : Fin 2 → ℕ := ![3, 2]; let k : Fin 2 → ℕ := ![2, 3]
    ∀ N : ℕ, (∀ (t : (i : Fin 2) → Fin (n i + 1)) (P : Multiset ((i : Fin 2) → Fin (n i + 1))),
      P.card = N → ∃ R, ReflTransGen (GridMove k n) P (R + Multiset.replicate 2 t)) ↔ 144 ≤ N := by
  intro n k N; rw [grid_threshold k n (by decide)]; rfl

-- Zero dimensions: there is just one corner and no moves, so the universal
-- stock needed to have q target pebbles is q itself.
example (q N : ℕ) : (∀ P : Multiset (Fin 0 → Bool), P.card = N → ∃ R,
    ReflTransGen (Move (fun _ => 2) (fun _ => true)) P
      (R + Multiset.replicate q (fun _ => true))) ↔ q ≤ N := by
  simpa using (sharp_threshold (I := Fin 0) (fun _ => 2) (fun _ => true) (by decide) q N).1
