/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeTuning
public import MathlibExt.GameTheory.CumulativeBestResponse
import Mathlib.Tactic

@[expose] public section

namespace Cslib.MachineLearning.Hedge

open Convexity Matrix Real Finset
open MathlibExt.GameTheory.CumulativeBestResponse

/-- **Hedge against the observed row frequencies.** Consider a matrix with losses in $[0,1]$.
Give every column initial weight one.
Run exponential weights with learning rate $\sqrt{8\log n/T}$ on the $n\ge1$ columns against an
arbitrary sequence of $T\ge1$ pure row moves. The total expected loss exceeds $T$ times the best
fixed response to the empirical row distribution by no more than $\sqrt{T\log(n)/2}$. The
minimum over column distributions is attained by a pure column.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.4, Proposition 18.4.1 and its proof, pp. 321–322.
The proposition bounds expected cumulative loss in its finite matrix game, and its proof
identifies the pure-column minimum. The explicit unit-weight calculation with natural
logarithm, including the single-column zero-rate case, is verified here. -/
theorem empirical_matrix_loss_bound {m n T : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (hn : 0 < n) (hT : 0 < T) (row : Fin T → Fin m) :
    let e := empiricalStrategy hT row
    let value := fun y : StdSimplex ℝ (Fin n) => y.weights ⬝ᵥ (Aᵀ *ᵥ e.weights)
    ∃ j : Fin n, IsMinOn value Set.univ (StdSimplex.single j) ∧
      algLoss (√(8 * log n / T)) (List.ofFn fun t => A (row t)) (fun _ => 1) ≤
        T * (⨅ y, value y) + √(T * log n / 2) := by
  intro e value
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨j, _, hmin⟩ := exists_min_image univ (cumScore Aᵀ row) hne
  have hbest (y : StdSimplex ℝ (Fin n)) : value (StdSimplex.single j) ≤ value y := by
    change _ ≤ y.weights ⬝ᵥ (Aᵀ *ᵥ e.weights)
    rw [payoff_eq_sum_rows Aᵀ y e.weights]
    apply le_sum_weights_mul
    intro k
    have h := hmin k (mem_univ _)
    rw [cumScore_eq_mul_payoff_empirical hT, cumScore_eq_mul_payoff_empirical hT] at h
    exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr hT)
  have level : (⨅ y, value y) = value (StdSimplex.single j) := by
    apply le_antisymm
    · exact ciInf_le ⟨_, Set.forall_mem_range.mpr hbest⟩ _
    · let _ : Nonempty (StdSimplex ℝ (Fin n)) := ⟨StdSimplex.single j⟩
      exact le_ciInf hbest
  let ls := List.ofFn fun t => A (row t)
  have hb : Bounded ls := by
    intro v hv i
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hv
    exact hA _ _
  have len : ls.length = T := List.length_ofFn
  have hloss : expertLoss j ls = T * value (StdSimplex.single j) := by
    simpa only [expertLoss, ls, List.map_ofFn, List.sum_ofFn, Function.comp_apply, cumScore,
      transpose_apply] using (cumScore_eq_mul_payoff_empirical hT Aᵀ row j)
  have bound : algLoss (√(8 * log n / ls.length)) ls (fun _ => 1) - expertLoss j ls ≤
      √(ls.length * log n / 2) := by
    by_cases hn' : 1 < n
    · exact regret_le_sqrt_half ls hb (len ▸ hT) hn' j
    · have : n = 1 := by omega
      subst n
      rw [algLoss_eq_expertLoss_of_const _ _ (fun _ => zero_lt_one)
        (fun l _ i k => congrArg l (Subsingleton.elim i k)) j, sub_self]
      exact sqrt_nonneg _
  rw [len, hloss] at bound
  exact ⟨j, fun y _ => hbest y, by rw [level]; linarith⟩

end Cslib.MachineLearning.Hedge
