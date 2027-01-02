/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FictitiousPlay.TwoByTwo
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.GameTheory.TwoByTwo
import Mathlib.Tactic

/-! # Tests for fictitious play in two-by-two games

* The game in which the row player receives $A = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ and
  the column player $B = \begin{pmatrix} 0 & 3 \\ 1 & 0 \end{pmatrix}$ has the row differences of
  $Z = \begin{pmatrix} 2 & -1/4 \\ 0 & 3/4 \end{pmatrix}$ and the column differences of $4/3$ times
  $-Z$. Every run of fictitious play of this game has a gain gap that tends to $0$, and the pair in
  which the row player plays its first action with probability $1/4$ and the column player with
  probability $1/3$ is a Nash equilibrium.
* The battle of the sexes, with $A$ as above and $B = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$,
  has the payoff differences of the game in which both players receive
  $\begin{pmatrix} 0 & -1 \\ -2 & 0 \end{pmatrix}$.

The examples about runs assume a run of fictitious play; every other hypothesis is proved. -/

namespace MathlibExtTest.GameTheory.FictitiousPlay.TwoByTwo

open _root_.MathlibExt.GameTheory.FictitiousPlay
open _root_.MathlibExt.GameTheory.FictitiousPlay.TwoByTwo
open _root_.MathlibExt.GameTheory.LemkeHowsonWanted
open Filter Topology Convexity

-- The payoffs of the row player.
private def A : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 1]]

-- The payoffs of the column player.
private def B : Fin 2 → Fin 2 → ℝ := ![![0, 3], ![1, 0]]

-- The zero-sum game with the same best replies.
private noncomputable def Z : Fin 2 → Fin 2 → ℝ := ![![2, -1 / 4], ![0, 3 / 4]]

-- The payoff differences of `(A, B)` are those of the zero-sum game `Z`, with the factor `4/3`
-- for the column player.
example : (∀ i i' j, A i j - A i' j = Z i j - Z i' j) ∧
    ∀ i j j', B i j - B i j' = 4 / 3 * (Z i j' - Z i j) := by
  refine ⟨fun i i' j => ?_, fun i j j' => ?_⟩
  · fin_cases i <;> fin_cases i' <;> fin_cases j <;> norm_num [A, Z]
  · fin_cases i <;> fin_cases j <;> fin_cases j' <;> norm_num [B, Z]

-- Every run of fictitious play of `(A, B)` has a gain gap that tends to `0`.
example (r : Run A B) :
    Tendsto (fun t => gainGap A B (frequency r.row t) (frequency r.col t)) atTop (𝓝 0) :=
  (tendsto_gainGap_frequency (fun j => by fin_cases j <;> norm_num [A])
    (fun i => by fin_cases i <;> norm_num [B]) r).1

-- The mixed strategy `(a, 1 - a)`.
private noncomputable def mix (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : StdSimplex ℝ (Fin 2) :=
  _root_.MathlibExt.GameTheory.TwoByTwo.firstProbEquiv.symm ⟨a, h0, h1⟩

-- The weights of `mix a`.
private lemma mix_weights (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (mix a h0 h1).weights 0 = a ∧ (mix a h0 h1).weights 1 = 1 - a := by
  have h := (mix a h0 h1).total_fin_two
  have e : (mix a h0 h1).weights 0 = a :=
    _root_.MathlibExt.GameTheory.TwoByTwo.firstProbEquiv_symm_weights_zero ⟨a, h0, h1⟩
  exact ⟨e, by linarith⟩

-- The pair `((1/4, 3/4), (1/3, 2/3))` is a Nash equilibrium of `(A, B)`.
example : IsBimatrixNash A B (mix (1 / 4) (by norm_num) (by norm_num))
    (mix (1 / 3) (by norm_num) (by norm_num)) := by
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i <;>
      simp [bilinPayoff, (mix_weights _ _ _).1, (mix_weights _ _ _).2, A, Fin.sum_univ_two,
        StdSimplex.weights_single, Finsupp.single_apply] <;> norm_num
  · fin_cases j <;>
      simp [bilinPayoff, (mix_weights _ _ _).1, (mix_weights _ _ _).2, B, Fin.sum_univ_two,
        StdSimplex.weights_single, Finsupp.single_apply] <;> norm_num

-- The column payoffs of the battle of the sexes.
private def B' : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 2]]

-- The common payoff with the same best replies.
private def C : Fin 2 → Fin 2 → ℝ := ![![0, -1], ![-2, 0]]

-- The payoff differences of the battle of the sexes are those of the common payoff `C`.
example : (∀ i i' j, A i j - A i' j = C i j - C i' j) ∧
    ∀ i j j', B' i j - B' i j' = 1 * (C i j - C i j') := by
  refine ⟨fun i i' j => ?_, fun i j j' => ?_⟩
  · fin_cases i <;> fin_cases i' <;> fin_cases j <;> norm_num [A, C]
  · fin_cases i <;> fin_cases j <;> fin_cases j' <;> norm_num [B', C]

end MathlibExtTest.GameTheory.FictitiousPlay.TwoByTwo
