/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.SquareLogLocalIndependence
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for square-logarithmic local independence

The same graph must satisfy the local condition on *every* relevant set while satisfying
the global bound. Neither the finite checks nor the asymptotic test separate those witnesses.
-/

namespace MathlibExtTest.GraphTheory.SquareLogLocalIndependence

open Filter MathlibExt.GraphTheory.LocalIndependenceErdosProblem804Wanted

-- Test the finite criterion away from the asymptotic regime, with a nonvacuous local
-- order and a global bound strictly below the ambient order. Here 2(2·30+1) = 122,
-- so the equality case in the local condition is essential.
example : ∃ G : SimpleGraph (Fin 256), HasLocalIndependence G 122 2 ∧
    ∀ I : Finset (Fin 256), G.IsIndepSet (I : Set (Fin 256)) → I.card < 200 := by
  let p : unitInterval := ⟨1 / 12, by norm_num, by norm_num⟩
  apply exists_localIndependence_of_exponential_bound (d := 30) (by decide) p 4 (by norm_num)
    (by decide)
  have hi := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have lo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hi lo
  norm_num only [Nat.cast_ofNat]
  rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num [p, Nat.choose_two_right]
  have bound : Real.exp (-2) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]; apply one_div_lt_one_div_of_lt (by norm_num)
    linarith [Real.add_one_le_exp 2]
  calc _ ≤ Real.exp (-2) + Real.exp (-2) := by
         apply add_le_add <;> apply Real.exp_le_exp.mpr <;> linarith
       _ < _ := by linarith

-- On the pentagon every triple contains an independent pair, but no triple is
-- independent. The local witnesses cannot be glued into a larger global one.
private abbrev pentagon := SimpleGraph.cycleGraph 5

example : HasLocalIndependence pentagon 3 2 ∧
    ∀ I : Finset (Fin 5), pentagon.IsIndepSet (I : Set (Fin 5)) → I.card ≤ 2 := by
  have nonedge : ∀ S : Finset (Fin 5), S.card = 3 →
      ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ pentagon.Adj i j := by decide
  have edge : ∀ S : Finset (Fin 5), S.card = 3 → ∃ i ∈ S, ∃ j ∈ S, pentagon.Adj i j := by decide
  constructor
  · intro S size; obtain ⟨i, hi, j, hj, ne, no⟩ := nonedge S size
    refine ⟨{i, j}, Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj), by simp [ne], ?_⟩
    intro a ha b hb ab adj
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact ab rfl | exact no adj | exact no adj.symm
  · intro I ind; by_contra! large
    obtain ⟨S, sub, size⟩ := Finset.exists_subset_card_eq (show 3 ≤ I.card by omega)
    obtain ⟨i, hi, j, hj, adj⟩ := edge S size
    exact ind (sub hi) (sub hj) adj.ne adj

-- Once the construction works for an order n, every larger vertex set also has the
-- promised independent set in that *same* graph. No restriction to a dyadic sequence.
example (γ : ℝ) (hγ : 0 < γ) : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    (∀ S : Finset (Fin n), ⌊Real.log n ^ 2⌋₊ ≤ S.card →
      ∃ I ⊆ S, ⌈Real.log n⌉₊ ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n))) ∧
    (∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → (I.card : ℝ) < (n : ℝ) ^ γ) := by
  filter_upwards [exists_square_log_below_power γ hγ] with n hn
  obtain ⟨G, loc, glob⟩ := hn
  refine ⟨G, ?_, glob⟩
  intro S hS; obtain ⟨T, hT, eq⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨I, hI, card, independent⟩ := loc T eq
  exact ⟨I, hI.trans hT, card, independent⟩

end MathlibExtTest.GraphTheory.SquareLogLocalIndependence
