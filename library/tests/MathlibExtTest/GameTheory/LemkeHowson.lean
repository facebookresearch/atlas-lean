/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LemkeHowson
import Mathlib.Order.Interval.Set.Infinite

/-! # Tests for `MathlibExt.GameTheory.LemkeHowson`

Pure strategies give matrix entries as expected payoffs. In a `1 × 2` game where player 2
strictly prefers the second column, the best responses are computed, the game is nondegenerate,
the pure profile `(0, 1)` is an equilibrium and `(0, 0)` is not, and the theorem applies. The
all-zero `2 × 2` game is degenerate and every profile is an equilibrium, so its set of
equilibria is infinite and `ncard` is `0`: the conclusion fails without nondegeneracy.

On a matrix with rows indexed by `Bool` and columns by `Fin 3`, transposing the matrix and swapping
the strategies keeps the expected payoff, and in constant-sum games the two expected payoffs add up
to the constant. At the pure equilibrium of a `2 × 1` game, the row and the column in the supports
earn the equilibrium payoffs, and the row outside the support earns less. -/

namespace MathlibExtTest.GameTheory.LemkeHowson

open Convexity MathlibExt.GameTheory.LemkeHowsonWanted

-- Test section: expected payoffs. Pure strategies give the matrix entry.
example (C : Fin 2 → Fin 3 → ℝ) (i : Fin 2) (j : Fin 3) :
    bilinPayoff C (StdSimplex.single i) (StdSimplex.single j) = C i j := by
  simp [bilinPayoff, Finsupp.single_apply]

-- The transpose of a matrix with rows indexed by `Bool` and columns by `Fin 3`, at a pair of pure
-- strategies: its expected payoff is the entry of the original matrix.
example (C : Bool → Fin 3 → ℝ) :
    bilinPayoff (fun j i => C i j) (StdSimplex.single 2) (StdSimplex.single true) = C true 2 := by
  rw [bilinPayoff_swap]
  simp [bilinPayoff, Finsupp.single_apply]

-- In the constant-sum game `(C, 1 - C)`, the two expected payoffs add up to `1` at every pair of
-- mixed strategies.
example (C : Bool → Fin 3 → ℝ) (x : StdSimplex ℝ Bool) (y : StdSimplex ℝ (Fin 3)) :
    bilinPayoff C x y + bilinPayoff (fun i j => 1 - C i j) x y = 1 := by
  rw [bilinPayoff_eq_sub_of_add_eq fun i j => add_sub_cancel (C i j) 1]
  ring

-- In the zero-sum game `(C, -C)`, the column player's expected payoff is the negative of the row
-- player's.
example (C : Bool → Fin 3 → ℝ) (x : StdSimplex ℝ Bool) (y : StdSimplex ℝ (Fin 3)) :
    bilinPayoff (fun i j => -C i j) x y = -bilinPayoff C x y := by
  rw [bilinPayoff_eq_sub_of_add_eq fun i j => add_neg_cancel (C i j), zero_sub]

-- Test section: a nondegenerate `1 × 2` game. Player 1 has one strategy; player 2 gets `0` from
-- column `0` and `1` from column `1`.

/-- Player 1's payoffs in the `1 × 2` test game. -/
def lhTestA : Fin 1 → Fin 2 → ℝ := fun _ _ => 0

/-- Player 2's payoffs in the `1 × 2` test game. -/
def lhTestB : Fin 1 → Fin 2 → ℝ := fun _ j => if j = 0 then 0 else 1

theorem lhTest_bestResponses₂ (x : StdSimplex ℝ (Fin 1)) : bestResponses₂ lhTestB x = {1} := by
  ext j
  simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.sum_univ_one, StdSimplex.weights_apply_eq_one, one_mul, lhTestB, Fin.forall_fin_two]
  fin_cases j <;> norm_num

example (y : StdSimplex ℝ (Fin 2)) : bestResponses₁ lhTestA y = Finset.univ := by
  ext i
  simp [bestResponses₁, lhTestA]

theorem lhTest_isNondegenerate : IsNondegenerate lhTestA lhTestB := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [lhTest_bestResponses₂, Finset.card_singleton]
    exact Finset.card_pos.2 x.support_weights_nonempty
  · calc (bestResponses₁ lhTestA y).card ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
      _ = 1 := Fintype.card_fin 1
      _ ≤ y.weights.support.card := Finset.card_pos.2 y.support_weights_nonempty

-- Player 2 playing column `1` against the only strategy of player 1 is an equilibrium.
example : IsBimatrixNash lhTestA lhTestB (StdSimplex.single 0) (StdSimplex.single 1) := by
  refine ⟨fun x' => by simp [bilinPayoff, lhTestA], fun y' => ?_⟩
  simp [bilinPayoff, lhTestB, Fin.sum_univ_two, Finsupp.single_apply]

-- Column `0` is not: player 2 gains by switching to column `1`.
example : ¬ IsBimatrixNash lhTestA lhTestB (StdSimplex.single 0) (StdSimplex.single 0) := by
  intro h
  have := h.2 (StdSimplex.single 1)
  norm_num [bilinPayoff, lhTestB, Finsupp.single_apply] at this

-- The theorem applies: the game has an odd number of equilibria.
example :
    Odd {p : StdSimplex ℝ (Fin 1) × StdSimplex ℝ (Fin 2) |
      IsBimatrixNash lhTestA lhTestB p.1 p.2}.ncard :=
  odd_ncard_isBimatrixNash lhTestA lhTestB lhTest_isNondegenerate

-- Test section: the all-zero `2 × 2` game. It is degenerate: against a pure strategy of player 1,
-- both columns are best responses.
example : ¬ IsNondegenerate (fun _ _ => 0 : Fin 2 → Fin 2 → ℝ) (fun _ _ => 0) := by
  rintro ⟨h, -⟩
  have hBR : bestResponses₂ (fun _ _ => 0 : Fin 2 → Fin 2 → ℝ) (StdSimplex.single 0) =
      Finset.univ := by
    ext j
    simp [bestResponses₂]
  have := h (StdSimplex.single 0)
  rw [hBR, StdSimplex.weights_single, Finsupp.support_single _ one_ne_zero] at this
  simp at this

-- Every profile of the zero game is an equilibrium, so the set of equilibria is infinite, its
-- `ncard` is `0`, and the conclusion of the theorem fails: nondegeneracy cannot be dropped.
example :
    ¬ Odd {p : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) |
      IsBimatrixNash (fun _ _ => 0) (fun _ _ => 0) p.1 p.2}.ncard := by
  have hall : {p : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) |
      IsBimatrixNash (fun _ _ => 0) (fun _ _ => 0) p.1 p.2} = Set.univ := by
    ext p
    simp [IsBimatrixNash, bilinPayoff]
  have : Infinite (StdSimplex ℝ (Fin 2)) :=
    (StdSimplex.equivIcc (R' := ℝ)).infinite_iff.2 (Set.Icc.infinite zero_lt_one)
  rw [hall, Set.ncard_univ, Nat.card_eq_zero_of_infinite]
  exact Nat.not_odd_zero

private def twoByOneA (i : Fin 2) (_ : Fin 1) : ℝ := if i = 0 then 3 else 1

private def twoByOneB (i : Fin 2) (_ : Fin 1) : ℝ := if i = 0 then 2 else 5

private noncomputable def halfFirst (i : Fin 2) : ℝ := if i = 0 then 1 / 2 else 0

/-- Different payoff matrices and unequal action counts distinguish the two label orders. -/
example : IsCompletelyLabelled twoByOneA twoByOneB halfFirst (fun _ => 1 / 3) := by
  refine ⟨mem_bestResponsePolytope_iff.mpr ⟨?_, ?_⟩,
    mem_bestResponsePolytope_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num [halfFirst]
  · intro j
    norm_num [Fin.sum_univ_two, halfFirst, twoByOneB]
  · intro j
    norm_num
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_one, Function.swap, twoByOneA]
  · intro l
    rcases l with i | j
    · fin_cases i
      · right
        norm_num [inl_mem_columnTightLabels, Fin.sum_univ_one, twoByOneA]
      · left
        rw [mem_tightLabels]
        norm_num [slack, halfFirst]
    · left
      rw [mem_tightLabels]
      norm_num [slack, Fin.sum_univ_two, halfFirst, twoByOneB]

/-- Making the first row constraint slack leaves that row label missing. -/
example : ¬ IsCompletelyLabelled twoByOneA twoByOneB halfFirst (fun _ => 1 / 4) := by
  intro h
  rcases h.2.2 (Sum.inl 0) with hr | hc
  · rw [mem_tightLabels] at hr
    norm_num [slack, halfFirst] at hr
  · norm_num [inl_mem_columnTightLabels, Fin.sum_univ_one, twoByOneA] at hc

/-- Even with every label covered, a violated column-polytope constraint rules out the pair. -/
example : ¬ IsCompletelyLabelled (fun i _ => if i = 0 then 3 else 4) twoByOneB halfFirst
    (fun _ => 1 / 3) := by
  intro h
  have hc := (mem_bestResponsePolytope_iff.mp h.2.1).2 1
  norm_num [Fin.sum_univ_one, Function.swap] at hc

/-- The cap is multiplied by the actual row weights; the first pure vector violates it. -/
example : (fun i : Fin 2 => if i = 0 then 1 else 0) ∉ bestResponsePolytope twoByOneB := by
  intro hx
  have h := (mem_bestResponsePolytope_iff.mp hx).2 0
  norm_num [Fin.sum_univ_two, twoByOneB] at h

-- Test section: completely labelled pairs and equilibria in the `2 × 1` game above, whose payoffs
-- are positive.

private lemma twoByOneA_pos (i : Fin 2) (j : Fin 1) : 0 < twoByOneA i j := by
  fin_cases i <;> norm_num [twoByOneA]

private lemma twoByOneB_pos (i : Fin 2) (j : Fin 1) : 0 < twoByOneB i j := by
  fin_cases i <;> norm_num [twoByOneB]

-- Row `0` against the only column is an equilibrium, with payoffs `u = 3` and `v = 2`.
private lemma twoByOne_isBimatrixNash :
    IsBimatrixNash twoByOneA twoByOneB (StdSimplex.single 0) (StdSimplex.single 0) := by
  rw [isBimatrixNash_iff]
  refine ⟨fun i hi => ?_, fun j _ => ?_⟩
  · have hi0 : i = 0 := by
      by_contra h
      simp [StdSimplex.weights_single, Ne.symm h] at hi
    subst hi0
    simp only [bestResponses₁, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i'
    fin_cases i' <;> norm_num [twoByOneA, StdSimplex.weights_single]
  · simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j'
    rw [Subsingleton.elim j' j]

-- At that equilibrium, row `0`, in the support of the row strategy, earns the row player's
-- expected payoff against the column strategy, while row `1`, outside the support, earns less.
example : ∑ j, twoByOneA 0 j * (StdSimplex.single 0 : StdSimplex ℝ (Fin 1)).weights j =
      bilinPayoff twoByOneA (StdSimplex.single 0) (StdSimplex.single 0) ∧
    ∑ j, twoByOneA 1 j * (StdSimplex.single 0 : StdSimplex ℝ (Fin 1)).weights j <
      bilinPayoff twoByOneA (StdSimplex.single 0) (StdSimplex.single 0) := by
  refine ⟨twoByOne_isBimatrixNash.row_payoff_eq_bilinPayoff (by simp), ?_⟩
  norm_num [bilinPayoff, Finsupp.single_apply, twoByOneA]

-- The only column, in the support of the column strategy, earns the column player's expected
-- payoff `2` against the row strategy.
example : ∑ i, (StdSimplex.single 0 : StdSimplex ℝ (Fin 2)).weights i * twoByOneB i 0 = 2 := by
  rw [twoByOne_isBimatrixNash.col_payoff_eq_bilinPayoff (by simp)]
  norm_num [bilinPayoff, Finsupp.single_apply, twoByOneB]

-- Rescaling that equilibrium by the payoffs gives the completely labelled pair `((1/2, 0), 1/3)`
-- checked by hand above.
private lemma twoByOne_isCompletelyLabelled :
    IsCompletelyLabelled twoByOneA twoByOneB halfFirst (fun _ => 1 / 3) := by
  have h := ((isCompletelyLabelled_correspondence _ _ twoByOneA_pos twoByOneB_pos).2.1 _ _
    twoByOne_isBimatrixNash).1
  have hu : bilinPayoff twoByOneA (StdSimplex.single 0) (StdSimplex.single 0) = 3 := by
    simp [bilinPayoff, Finsupp.single_apply, twoByOneA]
  have hv : bilinPayoff twoByOneB (StdSimplex.single 0) (StdSimplex.single 0) = 2 := by
    simp [bilinPayoff, Finsupp.single_apply, twoByOneB]
  convert h using 2 <;> rename_i k <;> fin_cases k <;>
    simp [halfFirst, hu, hv, StdSimplex.weights_single]

-- Normalising that pair gives back the pure equilibrium.
example : ∃ (x' : StdSimplex ℝ (Fin 2)) (y' : StdSimplex ℝ (Fin 1)),
    x' = StdSimplex.single 0 ∧ IsBimatrixNash twoByOneA twoByOneB x' y' := by
  obtain ⟨x', y', hx', -, hN⟩ := (isCompletelyLabelled_correspondence _ _ twoByOneA_pos
    twoByOneB_pos).1 halfFirst _ twoByOne_isCompletelyLabelled
    fun h => by simpa using congrFun (congrArg Prod.snd h) 0
  refine ⟨x', y', StdSimplex.ext (Finsupp.ext fun i => ?_), hN⟩
  rw [hx']
  fin_cases i <;> norm_num [halfFirst, Fin.sum_univ_two, StdSimplex.weights_single]

-- The game is nondegenerate, and the vector `(1/2, 0)` of the pair is a vertex of `P`.
private lemma twoByOne_isNondegenerate : IsNondegenerate twoByOneA twoByOneB := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · calc (bestResponses₂ twoByOneB x).card ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
      _ = 1 := Fintype.card_fin 1
      _ ≤ x.weights.support.card := Finset.card_pos.2 x.support_weights_nonempty
  · have hsub : bestResponses₁ twoByOneA y ⊆ {0} := by
      intro i hi
      simp only [bestResponses₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one,
        StdSimplex.weights_apply_eq_one, mul_one] at hi
      have := hi 0
      fin_cases i
      · simp
      · norm_num [twoByOneA] at this
    calc (bestResponses₁ twoByOneA y).card ≤ ({0} : Finset (Fin 2)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton 0
      _ ≤ y.weights.support.card := Finset.card_pos.2 y.support_weights_nonempty

example : halfFirst ∈ (bestResponsePolytope twoByOneB).extremePoints ℝ :=
  ((isCompletelyLabelled_correspondence _ _ twoByOneA_pos twoByOneB_pos).2.2
    twoByOne_isNondegenerate _ _ twoByOne_isCompletelyLabelled).1

end MathlibExtTest.GameTheory.LemkeHowson
