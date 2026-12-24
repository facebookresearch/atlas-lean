/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Pairwise distinguishing risk of score rankings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines statistical difference using
single-observation events. The ranking game on two independently sampled labels and its exact
regret are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairRankingReadoutRegret
open Finset
variable {I : Type*} [Fintype I]

/-- **Twice the winning mass of a pair ranking.** Draw one label from $p$ and one
from $q$. A larger score for the first wins and a tie earns half a point. Scaling by
two assigns scores $2,1,0$ to these three outcomes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan considers distinguishing tests for
distributions. This comparison uses two draws rather than a single tested label. -/
noncomputable def wins (p q s : I → ℝ) := ∑ i,∑ j,p i*q j*
  (if s j<s i then 2 else if s i=s j then 1 else 0)

/-- **Exact loss from inverted or tied likelihood ratios.** Compare two independent
labels, one from each of two finite laws with strictly positive reference masses. Ranking
by the likelihood ratio maximizes the winning mass. For a pair whose first ratio is
strictly larger, reversing the pair costs twice its cross-product gap and tying costs
one gap, in the doubled-score convention. An optimal score preserves every strict
ratio comparison and may order equal ratios arbitrarily. The identity is homogeneous
and uses no normalization; nonnegative normalized masses give the game interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines statistical distance through tests
of an individual sample. The paired ranking optimum, exact gap and equality cases are proved
here. -/
theorem regret (p q s : I → ℝ) (pos : ∀ i, 0 < q i) :
    let r := fun i ↦ p i/q i
    let gap := fun i j ↦ p i*q j-p j*q i
    let lost := fun i j ↦ if r j<r i then gap i j*
      (if s i<s j then 2 else if s i=s j then 1 else 0) else 0
    wins p q r-wins p q s=(∑ i,∑ j,lost i j) ∧ wins p q s≤wins p q r ∧
      (wins p q s=wins p q r ↔ ∀ i j,r i<r j → s i<s j) := by
  intro r gap lost
  let score := fun (u : I → ℝ) i j ↦ if u j<u i then (2:ℝ) else if u i=u j then 1 else 0
  let raw := fun i j ↦ p i*q j*(score r i j-score s i j)
  have cmp i j : r j<r i ↔ 0<gap i j := by
    dsimp [r,gap]; rw [div_lt_div_iff₀ (pos _) (pos _)]; exact sub_pos.symm
  have tied i j (h : r j=r i) : p i*q j=p j*q i := by
    dsimp [r] at h; field_simp [(pos _).ne'] at h; linarith
  have pair i j : raw i j+raw j i=lost i j+lost j i := by
    have eq : r i=r j → p i*q j=p j*q i := fun h ↦ tied i j h.symm
    dsimp only [raw,lost,score,gap]; split_ifs <;> grind only
  have total : wins p q r-wins p q s=∑ i,∑ j,raw i j := by
    dsimp [wins,raw,score]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
  have id : wins p q r-wins p q s=∑ i,∑ j,lost i j := by
    have sums := sum_congr (s₁ := (univ : Finset I)) rfl
      (fun i _ ↦ sum_congr (s₁ := univ) rfl (fun j _ ↦ pair i j))
    simp_rw [sum_add_distrib] at sums
    rw [sum_comm (f := fun i j ↦ raw j i),sum_comm (f := fun i j ↦ lost j i)] at sums
    rw [total]; linarith
  have nn i j : 0≤lost i j := by
    dsimp only [lost]; by_cases h : r j<r i
    · rw [ite_eq_left h]; exact mul_nonneg ((cmp _ _).mp h).le (by split_ifs <;> norm_num)
    · rw [ite_eq_right h]
  refine ⟨id,by
    linarith [sum_nonneg (s := univ) (fun i _ ↦ sum_nonneg (s := univ) (fun j _ ↦ nn i j))],?_⟩
  constructor
  · intro eq i j gt; have z : (∑ i,∑ j,lost i j)=0 := by linarith
    have row := (sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ sum_nonneg (fun j _ ↦ nn i j))).mp z j (mem_univ _)
    have cell := (sum_eq_zero_iff_of_nonneg (fun k _ ↦ nn j k)).mp row i (mem_univ _)
    have plus := (cmp _ _).mp gt; dsimp only [lost] at cell; rw [ite_eq_left gt] at cell
    rcases lt_trichotomy (s i) (s j) with h|h|h
    · exact h
    · simp [h] at cell; linarith
    · rw [ite_eq_left h] at cell; linarith
  · intro ok; have cells i j : lost i j=0 := by
      dsimp only [lost]; by_cases h : r j<r i
      · have ss := ok _ _ h; simp [h,not_lt.mpr ss.le,ss.ne.symm]
      · simp [h]
    simp_rw [cells,sum_const_zero] at id; linarith

end MathlibExt.Probability.PairRankingReadoutRegret
