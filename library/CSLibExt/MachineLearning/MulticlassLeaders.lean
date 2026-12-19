/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Multiclass prediction with a perfect expert

An explicit distribution on the labels charges each mistake probability to the reduction in
the logarithm of the number of consistent experts. Its construction does not need a binary vote.
-/

@[expose] public section

namespace Cslib.MachineLearning.MulticlassLeaders

open Finset

variable {E C : Type*} [Fintype C] [DecidableEq C]

private noncomputable def quota (x : ℝ) := if 0 < x then max 0 (1 + Real.log x / Real.log 4) else 0
private def keep (L : Finset E) (a : E → C) (c : C) := L.filter fun e => a e = c
private noncomputable def freq (L : Finset E) (a : E → C) (c : C) : ℝ :=
  ((keep L a c).card : ℝ) / L.card

private theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring

private theorem qnn (x : ℝ) : 0 ≤ quota x := by unfold quota; split <;> simp

omit [DecidableEq C] in
private theorem small_mass (x : C → ℝ) (hn : ∀ c, 0 ≤ x c) (hs : ∑ c, x c = 1) :
    ∑ c, quota (x c) ≤ 1 := by
  classical
  let T := univ.filter fun c => 0 < quota (x c)
  have old : ∑ c, quota (x c) = ∑ c ∈ T, quota (x c) := by
    symm; apply sum_subset (subset_univ T); intro c _ hc
    exact (qnn _).antisymm' (le_of_not_gt fun h => hc (by simp [T,h]))
  rw [old]
  have hx c : x c ≤ 1 := hs ▸ single_le_sum (f := x) (fun j _ => hn j) (mem_univ c)
  have logPos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  by_cases small : T.card ≤ 1
  · have upper (c : C) (_ : c ∈ T) : quota (x c) ≤ 1 := by
      unfold quota; split_ifs with pos
      · have t := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos pos.le (hx c)) logPos.le
        exact max_le (by norm_num) (by linarith)
      · norm_num
    have b := sum_le_card_nsmul T (fun c => quota (x c)) 1 upper
    simpa using b.trans (by simpa using (show (T.card : ℝ) ≤ 1 by exact_mod_cast small))
  · have tt : (2 : ℝ) ≤ T.card := by exact_mod_cast (by omega : 2 ≤ T.card)
    have bound (c) (h : c ∈ T) : Real.log 4 * quota (x c) ≤ Real.log 2 + 2*x c - 1 := by
      have hq : 0 < quota (x c) := (mem_filter.mp h).2
      have pos : 0 < x c := by by_contra np; simp [quota,np] at hq
      have hraw : 0 < 1 + Real.log (x c) / Real.log 4 := by simpa [quota,pos] using hq
      rw [quota, ite_eq_left pos, max_eq_right hraw.le, mul_add, mul_one,
        mul_div_cancel₀ _ logPos.ne']
      have tangent := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ)<2) pos)
      rw [Real.log_mul (by norm_num) pos.ne'] at tangent
      linarith [log_four]
    have b := sum_le_sum bound
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum] at b
    simp only [sum_const,nsmul_eq_mul, mul_one] at b
    have mass : ∑ c ∈ T, x c ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun c _ _ => hn c)).trans_eq hs
    have loglt : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have cross := mul_nonneg (sub_nonneg.mpr tt) (sub_nonneg.mpr loglt)
    apply (mul_le_mul_iff_right₀ logPos).mp; rw [mul_one]; nlinarith [log_four]

/-- **Randomized prediction from the surviving votes in a finite alphabet.**
For a nonempty finite label set and a nonempty finite set of experts consistent with the
previous outcomes, let $x_c$ be the fraction voting for label $c$. Give each positive vote
fraction a minimum mass $\max(0,1+\log_4 x_c)$ and give zero the minimum mass zero. Divide
the unassigned probability equally among all labels. The advice for this round is observed
before the outcome.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 18.2, p. 331, asks for a randomized mistake guarantee when there
are more than two labels and a perfect expert. The minimum-mass construction here is our
prediction rule, not the rule suggested in the exercise. -/
noncomputable def probability (L : Finset E) (a : E → C) (c : C) : ℝ :=
  let b (j : C) :=
    let x := ((L.filter fun e => a e = j).card : ℝ) / L.card
    if 0 < x then max 0 (1 + Real.log x / Real.log 4) else 0
  b c + (1 - ∑ j, b j) / Fintype.card C

private theorem sum_freq (L : Finset E) (h : L.Nonempty) (a : E → C) : ∑ j, freq L a j = 1 := by
  have z := sum_card_fiberwise_eq_card_filter L (univ : Finset C) a
  have zzNat : (∑ j, (keep L a j).card) = L.card := by simpa [keep] using z
  simp only [freq, ← sum_div]
  have zz : (∑ j, ((keep L a j).card : ℝ)) = (L.card : ℝ) := by exact_mod_cast zzNat
  rw [zz, div_self (by exact_mod_cast (card_pos.mpr h).ne')]

private theorem residual_nn (L : Finset E) (h : L.Nonempty) (a : E → C) :
    0 ≤ (1 - ∑ j, quota (freq L a j)) / Fintype.card C := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sub_nonneg.mpr (small_mass _ (fun c => by dsimp [freq]; positivity) (sum_freq L h a))

/-- **The multiclass prediction masses form a probability distribution.**
On any finite nonempty alphabet, for any finite nonempty set of active experts and any advice
from those experts, each label receives a nonnegative mass and the masses sum to one. A label
with no supporter can still receive part of the uniformly distributed remainder.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 18.2, p. 331, asks for a prediction guarantee when the finite
alphabet has more than two labels. Normalization of the construction above, including one-
and two-label alphabets, is proved here. -/
theorem probability_law [Nonempty C] (L : Finset E) (h : L.Nonempty) (a : E → C) :
    (∀ c, 0 ≤ probability L a c) ∧ (∑ c, probability L a c) = 1 := by
  refine ⟨fun c => add_nonneg (qnn _) (residual_nn L h a), ?_⟩
  change (∑ c, (quota (freq L a c) + (1 - ∑ j, quota (freq L a j)) / Fintype.card C)) = 1
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by exact_mod_cast (Fintype.card_pos (α := C)).ne')]; ring

/-- **Expected error count along a fixed multiclass prediction sequence.**
At each round of a fixed finite sequence of expert votes and correct labels, predict using
the current distribution and retain only experts whose vote was correct. With a perfect
survivor the expected mistake count is the sum over rounds of one minus the mass of the
actual outcome. No distribution over the advice or correct labels is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 18.2, p. 331, asks for an expected mistake bound with a perfect
expert and more than two labels. This recursion for the rule defined here is our formulation. -/
noncomputable def expected (L : Finset E) : List ((E → C) × C) → ℝ
  | [] => 0
  | (a,c) :: rs => 1 - probability L a c + expected (L.filter fun e => a e = c) rs

/-- **A perfect expert guarantees at most a base-four logarithm of expected mistakes.**
On any finite nonempty alphabet, begin with a nonempty finite set of $n$ experts. On a fixed
finite sequence of votes and outcomes suppose one of those experts is always right. When
predictions follow the probability rule above, the expected mistake count is at most
$\log_4 n$. This includes the single-expert and empty-horizon cases. The bound need not
hold on sequences without a perfect expert.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 18.2, p. 331, asks for the $\log_4 n$ upper bound with $q>2$
possible outcomes. The proof for the explicit minimum-mass rule and its extension to every
finite nonempty alphabet are given here. -/
theorem expected_le_log_four (L : Finset E) (rs : List ((E → C) × C))
    (perfect : ∃ e ∈ L, ∀ r ∈ rs, r.1 e = r.2) : expected L rs ≤ Real.logb 4 L.card := by
  induction rs generalizing L with
  | nil =>
    have one : 1 ≤ L.card := card_pos.mpr ⟨_, perfect.choose_spec.1⟩
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast one)) (Real.log_pos (by norm_num)).le
  | cons r rs ih =>
    obtain ⟨a,c⟩ := r
    obtain ⟨e,he,pe⟩ := perfect
    let K := keep L a c
    have ek : e ∈ K := mem_filter.mpr ⟨he,pe _ (List.mem_cons_self ..)⟩
    have hk : 0 < (K.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨e,ek⟩
    have hl : 0 < (L.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨e,he⟩
    have tail := ih K ⟨e,ek,fun r hr => pe r (List.mem_cons_of_mem _ hr)⟩
    have fq : 0 < freq L a c := div_pos hk hl
    have minMass : 1 + Real.log (freq L a c) / Real.log 4 ≤ probability L a c := by
      change _ ≤ quota (freq L a c) + _
      refine le_trans ?_ (le_add_of_nonneg_right (residual_nn L ⟨e,he⟩ a))
      rw [quota, ite_eq_left fq]; exact le_max_right ..
    have ratioLog : Real.log (freq L a c) = Real.log K.card - Real.log L.card :=
      Real.log_div hk.ne' hl.ne'
    change 1 - probability L a c + expected K rs ≤ _
    rw [ratioLog, sub_div] at minMass; unfold Real.logb at tail ⊢; linarith

end Cslib.MachineLearning.MulticlassLeaders
