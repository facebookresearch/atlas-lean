/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Auditing regret from a fixed number of undisclosed positive labels -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MissingLabelRegret
open Finset

/-- **Regret after completing a binary outcome log.** In the missing block, the forecaster
predicted one with probability $p_i$, and $S$ is the set of true positive labels. The
block contributes the expected zero-one loss for these fixed outcomes, not a realized random loss.
Outside the block, learner loss is $L$ and the constant predictors zero and one have losses $a,b$.
The benchmark is the better of those two predictors on the entire log. Thus the comparator
is not an oracle allowed to switch between the observed and unobserved rounds.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, defines regret against
a fixed action. The missing-label audit functional is defined here. -/
def regret {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (L a b : ℝ) (S : Finset I) :=
  L + (∑ i, if i ∈ S then 1 - p i else p i) - min (a + S.card) (b + Sᶜ.card)

private theorem ledger {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (L a b : ℝ)
    (S : Finset I) :
    regret p L a b S = L + (∑ i, p i) + S.card - 2 * (∑ i ∈ S, p i)-
      min (a + S.card) (b + Sᶜ.card) := by
  have eq (i) : (if i ∈ S then 1 - p i else p i) = p i + (if i ∈ S then 1 - 2 * p i else 0) := by
    split_ifs <;> ring
  dsimp [regret]; simp_rw [eq, sum_add_distrib,← sum_filter]; simp [sum_sub_distrib,← mul_sum]; ring

private theorem ordered {I : Type*} (p : I → ℝ) (S T : Finset I) (eq : S.card = T.card)
    (low : ∀ i ∈ S, ∀ j ∉ S, p i ≤ p j) : (∑ i ∈ S, p i) ≤ ∑ i ∈ T, p i := by
  classical
  have cards : (S \ T).card = (T \ S).card := by simp [card_sdiff, inter_comm, eq]
  have e : (∑ i ∈ S \ T, p i) ≤ ∑ i ∈ T \ S, p i := by
    rcases (S \ T).eq_empty_or_nonempty with z|ne
    · have f : (T \ S).card=0 := by rw [← cards, z, card_empty]
      rw [z, card_eq_zero.mp f]
    · obtain ⟨k, mem, maximal⟩ := exists_max_image (S \ T) p ne
      calc
        _ ≤ ∑ _i ∈ S \ T, p k := sum_le_sum maximal
        _ = ∑ _i ∈ T \ S, p k := by simp [cards]
        _ ≤ _ := sum_le_sum fun j hj => low k (mem_sdiff.mp mem).1 j (mem_sdiff.mp hj).2
  have A := sum_sdiff (f := p) (inter_subset_left (s₁ := S) (s₂ := T))
  have B := sum_sdiff (f := p) (inter_subset_right (s₁ := S) (s₂ := T))
  have ds : S \ (S ∩ T) = S \ T := by ext j; simp
  have dt : T \ (S ∩ T) = T \ S := by ext j; simp
  rw [ds] at A; rw [dt] at B; linarith

/-- **Sharp regret interval endpoints at a fixed missing count.** Suppose exactly $k$ of
the missing labels are positive. Take any $k$ smallest predicted probabilities $S$ and any
$k$ largest $T$, with arbitrary ties. The largest regret is the ledger at $S$ and the least
is the ledger at $T$. Their difference is twice the difference of the two probability sums;
it is independent of the observed losses and which constant expert wins in hindsight.
The extremal values are attained, but intermediate real numbers need not be attainable.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, gives the comparator.
The fixed-count audit interval and diameter are proved here. -/
theorem extrema {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (L a b : ℝ) (k : ℕ)
    (S T : Finset I) (s : S.card = k) (t : T.card = k) (small : ∀ i ∈ S, ∀ j ∉ S, p i ≤ p j)
    (large : ∀ i ∈ T, ∀ j ∉ T, p j ≤ p i) : let R := regret p L a b
    let vals := {z : ℝ | ∃ U : Finset I, U.card=k ∧ z=R U}
    IsGreatest vals (R S) ∧ IsLeast vals (R T) ∧ R S - R T=2 * ((∑ i ∈ T, p i)-∑ i ∈ S, p i) := by
  intro R vals
  have bound (U : Finset I) (u : U.card=k) : R T ≤ R U ∧ R U ≤ R S := by
    have m := ordered p S U (s.trans u.symm) small
    have M := ordered (fun i => -p i) T U (t.trans u.symm)
      (fun i hi j hj => neg_le_neg (large i hi j hj))
    simp only [sum_neg_distrib] at M; dsimp only [R]; simp only [ledger, card_compl, s, t, u]
    constructor <;> linarith
  refine ⟨⟨⟨S, s, rfl⟩, ?_⟩,⟨⟨T, t, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨U, u, rfl⟩; exact (bound U u).2
  · rintro _ ⟨U, u, rfl⟩; exact (bound U u).1
  · dsimp only [R]; simp only [ledger, card_compl, s, t]; ring

/-- **When missing labels carry no information about regret.** For $0<k<n$ and $n$ missing rounds,
the regret is the same for all $k$-positive completions if and only if all missing rounds had the
same forecast. More generally, for fixed $k$ and common values of $L,a,b$, two forecasting logs give
the same differences in regret between every pair of completions exactly when their missing
prediction vectors differ by a constant across rounds. Thus the collection of audit contrasts
identifies the prediction vector up to an additive constant over real vectors; the bounds on
probabilities can determine that constant.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, defines regret.
The identifiability of forecasts from audit contrasts is proved here. -/
theorem contrasts {I : Type*} [Fintype I] [DecidableEq I] (p q : I → ℝ) (L a b : ℝ) (k : ℕ)
    (pos : 0 < k) (room : k < Fintype.card I) :
    (∀ S T : Finset I, S.card = k → T.card = k → regret p L a b S - regret p L a b T =
      regret q L a b S - regret q L a b T) ↔ ∀ i j, p i - q i=p j - q j := by
  classical
  constructor
  · intro all i j; by_cases eq : i=j
    · rw [eq]
    let U := (univ.erase i).erase j
    have mem : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm eq, mem_univ _⟩
    obtain ⟨F, sub, size⟩ := exists_subset_card_eq (s := U) (n := k - 1) (by
      dsimp [U]; rw [card_erase_of_mem mem, card_erase_of_mem (mem_univ i), card_univ]; omega)
    have ni : i ∉ F := fun h => (mem_erase.mp (mem_of_mem_erase (sub h))).1 rfl
    have nj : j ∉ F := fun h => (mem_erase.mp (sub h)).1 rfl
    have e := all (insert i F) (insert j F) (by rw [card_insert_of_notMem ni]; omega)
      (by rw [card_insert_of_notMem nj]; omega)
    simp only [ledger, card_compl, card_insert_of_notMem ni, card_insert_of_notMem nj,
      sum_insert ni, sum_insert nj] at e
    linarith
  · intro eq S T s t; obtain ⟨i, _⟩ := card_pos.mp (s ▸ pos)
    have per (j) : p j = q j + (p i - q i) := by linarith [eq j i]
    simp only [ledger, card_compl, s, t]
    have sums (U : Finset I) : (∑ j ∈ U, p j) = (∑ j ∈ U, q j) + U.card * (p i - q i) := by
      calc
        _ = ∑ j ∈ U, (q j + (p i - q i)) := sum_congr rfl fun j _ => per j
        _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [sums S, sums T, s, t]; ring

end MathlibExt.GameTheory.MissingLabelRegret
