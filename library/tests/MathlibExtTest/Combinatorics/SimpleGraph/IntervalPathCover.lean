/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.IntervalPathCover

namespace IntervalPathCoverTest
open SimpleGraph SimpleGraph.IntervalPathCover

private def graph {V : Type*} (l r : V → ℕ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance {V : Type*} [DecidableEq V] (l r : V → ℕ) : DecidableRel (graph l r).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ _ ≤ _ ∧ _ ≤ _))

-- Four point intervals lie in a long interval; a fifth point sits outside it. Deleting
-- the long interval leaves five components. Three leaves cannot all follow it in one path.
private def l (i : Fin 6) : ℕ := if i = 0 then 0 else 2 * i.val - 1
private def r (i : Fin 6) : ℕ := if i = 0 then 7 else l i
private abbrev G := graph l r
private theorem model : Model G l r := ⟨by decide, fun _ _ => Iff.rfl⟩
private abbrev P : List (List (Fin 6)) := [[1, 0, 2], [3], [4], [5]]
example : greedy l r Finset.univ = P := by decide +kernel
example : count G ∅ = 2 ∧ count G {0} = 5 := by decide +kernel
private theorem pass : check G P {0} = true := by decide +kernel
example : ¬ ∃ Q, Cover G Q ∧ Q.length ≤ 3 := by
  rintro ⟨Q, h, small⟩
  have least := (optimal_of_check G pass).1 Q h
  change 4 ≤ Q.length at least
  omega
example : (tightCuts G (greedy l r Finset.univ)).Nonempty := tightCuts_nonempty model
example : check G P ∅ = false ∧ check G [[1, 0, 2], [0, 3], [4], [5]] {0} = false := by
  decide +kernel

-- A triangle of three identical point intervals is covered by one (non-induced) path.
-- Label order breaks all ties. Its empty separator is already tight.
private abbrev point := fun _ : Fin 3 => (2 : ℕ)
private abbrev clique := graph point point
example : greedy point point Finset.univ = [[0, 1, 2]] := by decide +kernel
example : check clique [[0, 1, 2]] ∅ = true := by decide +kernel
example : ∃ a b, ∃ w : clique.Walk a b, w.IsHamiltonian := by
  apply (hamiltonian_iff (G := clique) (l := point) (r := point) ⟨fun _ => le_rfl, fun _ _ =>
    Iff.rfl⟩).mpr
  intro X
  have cp := ((check_iff clique [[0, 1, 2]] ∅).mp (by decide +kernel)).1
  exact separator_bound cp X

-- With no vertices, both the optimal number of paths and the maximum deficiency are zero.
private abbrev none := fun _ : Fin 0 => (0 : ℕ)
example : greedy none none Finset.univ = [] ∧ check (graph none none) [] ∅ = true := by
  decide +kernel

end IntervalPathCoverTest
