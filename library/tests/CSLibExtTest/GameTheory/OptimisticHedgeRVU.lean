/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.OptimisticHedgeRVU
import Mathlib.Tactic.NormNum

/-!
# Tests for the RVU property of optimistic algorithms

* With two actions and step size `1/2`, some online algorithm following the optimistic Hedge
  update has the RVU property with `α = 2 log 2`, `β = 1/2` and `γ = 1/2`.
* The step size `1/2` is the largest one for which `β ≤ γ`: `η = 1` fails it.
* For step size `1`, the linear rate `c` of the regret against the alternating losses is positive.
* The remaining examples check one action at `η = 1/2`, the losing weights in rounds two and
  three under alternating losses, and the tuned regret bound for a player in a repeated game.
-/

namespace CSLibExtTest.GameTheory.OptimisticHedgeRVU

open Cslib.GameTheory.OptimisticHedgeRVU

example : ∃ A : SimplexAlgorithm 2, HasRVUProperty A (2 * Real.log 2) (1 / 2) (1 / 2) := by
  obtain ⟨⟨A, hA0, hA1, hA⟩, hall⟩ :=
    rvu_optimisticFTRL_optimisticHedge.{0}.2.2.2.1 2 le_rfl (1 / 2)
    (by norm_num) le_rfl
  refine ⟨A, ?_⟩
  have h := hall A hA0 hA1 hA
  convert h using 2 <;> norm_num
  ring

example : ¬ ((1 : ℝ) ≤ 1 / (4 * 1)) := by
  rw [rvu_optimisticFTRL_optimisticHedge.{0}.2.2.1 1 one_pos]
  norm_num

example : 0 < ((1 + Real.exp (-1))⁻¹ + (1 + Real.exp (-(2 * 1)))⁻¹ - 1) / 2 :=
  (rvu_optimisticFTRL_optimisticHedge.{0}.2.2.2.2 1 one_pos).1

open Finset Real
open MathlibExt.GameTheory.OptimisticHedge (optimisticHedge)

-- With one action at η = 1/2, any positive α works for any initial prediction.
-- Regret is zero and play never moves.
example (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : SimplexAlgorithm 1, HasRVUProperty A δ (1 / 2) (1 / 2) ∧
      ∀ ℓ T, (∑ t ∈ range T, ∑ a, ℓ (t + 1) a * (A.play ℓ (t + 1) a - 1)) = 0 ∧
        A.play ℓ (T + 1) = A.play ℓ T := by
  obtain ⟨_, hall, hone⟩ := rvu_all_actions_and_game.2.1
  obtain ⟨⟨A, hA⟩, hrvu⟩ := ((hall 1 one_pos).2.2.2 (1 / 2) (by norm_num)).2 le_rfl
  refine ⟨A, ?_, fun ℓ T => ?_⟩
  · convert hrvu A hA δ hδ using 2 <;> norm_num
  · have h := hone A ℓ T (fun _ => 1) (by simp)
    exact ⟨h.1, h.2 T⟩

-- The first two nonuniform plays put the stated weights on the losing actions.
example :
    let ℓ : ℕ → Fin 2 → ℝ := fun t => if t = 0 then 0 else if t % 2 = 1 then ![1, 0] else ![0, 1]
    ∃ A : SimplexAlgorithm 2, A.play ℓ 2 1 = (1 + exp (-1))⁻¹ ∧
      A.play ℓ 3 0 = (1 + exp (-(1 / 2)))⁻¹ := by
  intro ℓ
  have h := (rvu_all_actions_and_game.2.1.2.1 2 (by decide)).2.2.2 (1 / 2) (by norm_num)
  obtain ⟨A, hA⟩ := (h.2 le_rfl).1
  have hp := ((rvu_all_actions_and_game.2.2.2 (1 / 2) (by norm_num)).2 _ (hA ℓ)).1 0
  exact ⟨A, by norm_num at hp; exact hp.symm⟩

-- Use the game's own loss bounds, with play t facing loss t + 1.
example {m : ℕ} (n : Fin m → ℕ) [∀ i, NeZero (n i)]
    (cost : Fin m → (∀ i, Fin (n i)) → ℝ) (hc : ∀ i s, 0 ≤ cost i s ∧ cost i s ≤ 1)
    (η : ℝ) (hη : 0 < η) (i : Fin m) (hn : 2 ≤ n i) (T : ℕ) (hT : 0 < T)
    (ht : η = min (1 / 2) (√(log (n i) / T)))
    (u : Fin (n i) → ℝ) (hu : ∀ a, 0 ≤ u a) (hs : ∑ a, u a = 1) :
    let r := (optimisticHedge m n cost hc η hη).val
    ∑ t ∈ range T, ∑ a, r.2 (t + 1) i a * (r.1 t i a - u a) ≤
      2 * √((T : ℝ) * log (n i)) + 2 * log (n i) := by
  intro r
  obtain ⟨_, _, hz, _, hb, _⟩ := (optimisticHedge m n cost hc η hη).property
  have h := (rvu_all_actions_and_game.2.2.1 m n cost hc η hη i).2.2
  refine h T hT hn ht (hz i) ?_ u hu hs
  rintro (_ | t) a
  · have h0 : r.2 0 i = 0 := hz i
    change 0 ≤ r.2 0 i a ∧ r.2 0 i a ≤ 1
    simp [h0]
  · exact hb t i a

end CSLibExtTest.GameTheory.OptimisticHedgeRVU
