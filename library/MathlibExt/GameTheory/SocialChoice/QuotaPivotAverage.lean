/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.WeightedVoting
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Pivotal power averaged over quota choice -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.QuotaPivotAverage

open Finset

/-- **Pivotal quotas for a fixed predecessor weight.** In a weighted election with integer
weights and positive total weight $W$, index quotas by $t=0,\ldots,W-1$, with actual
threshold $t+1$. If the weight already present is $b$ and the next player's weight is $w$,
then this player changes the decision exactly when $b<t+1≤b+w$
(`pivots_iff_isPivotal_weightedGame`). Zero-weight players therefore never change the decision
(`not_pivots_zero`).

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3 and Remark 12.3.4, p. 208, describe
pivotal power in a fixed-quota stockholder game. The quota index convention is defined here. -/
def Pivots (b w t : ℕ) : Prop := b<t + 1 ∧ t + 1 ≤ b + w

instance (b w t : ℕ) : Decidable (Pivots b w t) := by unfold Pivots; infer_instance

/-- **`Pivots` is pivotality in the weighted voting game with quota $t+1$.** For weights $w$, a
coalition $T$ and a player $i\notin T$, `Pivots` holds for the weight of $T$, the weight of $i$
and the index $t$ exactly when $i$ is pivotal for $T$ in the weighted voting game with quota
$t+1$, that is, when adding $i$ turns $T$ from losing into winning.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 12.3.4, p. 208, describes a player whose arrival
turns a losing coalition into a winning one. The equivalence is derived here. -/
theorem pivots_iff_isPivotal_weightedGame {I : Type*} [Fintype I] (w : I → ℕ) {T : Finset I}
    {i : I} (hi : i ∉ T) (t : ℕ) :
    Pivots (∑ j ∈ T, w j) (w i) t ↔
      SimpleGame.IsPivotal (WeightedVoting.weightedGame w (t + 1) t.succ_pos) ↑T i :=
  (WeightedVoting.isPivotal_weightedGame_coe_iff_of_notMem hi).symm

/-- **A player of weight zero is never pivotal.** For every predecessor weight $b$ and quota
index $t$, `Pivots b 0 t` fails.

Source: derived here from the definition of `Pivots`, following Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors'
13 December 2016 edition, Remark 12.3.4, p. 208. -/
theorem not_pivots_zero (b t : ℕ) : ¬ Pivots b 0 t := by unfold Pivots; omega

/-- **One arrival order gives a consecutive quota block.** For natural predecessor weight
$b$ and voter weight $w$ with $b+w≤W$, the set of pivotal quota indices inside $0,\ldots,W-1$
is the half-open interval $[b,b+w)$. It contains exactly $w$ indices. For arbitrary real
quota masses $a_t$, their total on this block is the difference of the cumulative masses
up to $b+w$ and $b$. No positivity is required for the finite sum identity.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 12.3.4, p. 208, describes a switch from
losing to winning. The block formula for variable quotas and its mass identity are proved here. -/
theorem quota_block (W b w : ℕ) (cap : b + w ≤ W) (a : ℕ → ℝ) :
    let S := (range W).filter (fun t => Pivots b w t)
    S=Ico b (b + w) ∧ S.card=w ∧ (∑ t ∈ range W, if Pivots b w t then a t else 0) =
      (∑ t ∈ range (b + w), a t) - (∑ t ∈ range b, a t) := by
  intro S
  have eq : S=Ico b (b + w) := by
    apply Finset.ext; intro t
    change t ∈ filter _ (range W) ↔ t ∈ Ico b (b + w)
    rw [mem_filter, mem_range, mem_Ico]; unfold Pivots; omega
  refine ⟨eq, ?_, ?_⟩
  · rw [eq, Nat.card_Ico]; omega
  · rw [← sum_filter]; change (∑ i ∈ S, a i) = _
    rw [eq, sum_Ico_eq_sub a (by omega)]

/-- **Uniform quotas average pivotal power back to weight share.** Take finitely many voters
with nonnegative integer weights summing to $W>0$. In each of finitely many arrival orders,
describe a focal voter's predecessors by any set not containing it. At each fixed quota,
compute its pivotal probability under the given nonnegative, normalized order weights. The
average of these probabilities over all $W$ positive quotas equals the voter's weight divided
by $W$, even for a nonuniform law on orders. More generally a separate law on quotas weights
each predecessor block by a difference of its cumulative masses. The joint law factors here;
quota and arrival order are not selected dependently.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3 and Remark 12.3.4, p. 208, give
the fixed-quota interpretation for uniformly random arrival order. The quota averaging identity
and the extension to arbitrary order laws are proved here. -/
theorem average {I K : Type*} [Fintype I] [Fintype K]
    (weight : I → ℕ) (voter : I) (prev : K → Finset I) (missing : ∀ k, voter ∉ prev k)
    (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (mass : (∑ k, p k) = 1) (W : ℕ) (total : (∑ i, weight i) = W)
     : let b := fun k => ∑ i ∈ prev k, weight i
    let power := fun t => ∑ k, if Pivots (b k) (weight voter) t then p k else 0
    ((∑ t ∈ range W, power t) / W = (weight voter : ℝ) / W) ∧ (∀ t, power t ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ a : ℕ → ℝ, (∑ t ∈ range W, a t * power t) = ∑ k, p k*
      ((∑ t ∈ range (b k + weight voter), a t) - (∑ t ∈ range (b k), a t)) := by
  classical
  intro b power
  have cap (k : K) : b k + weight voter ≤ W := by
    have sub : prev k ⊆ univ.erase voter := by
      intro i hi; apply mem_erase.mpr; exact ⟨fun e => missing k (e ▸ hi), mem_univ _⟩
    have le := sum_le_sum_of_subset_of_nonneg (f := weight) sub (fun i _ _ => Nat.zero_le _)
    have all := sum_erase_add (s := univ) weight (mem_univ voter); dsimp [b]; omega
  have weighted (a : ℕ → ℝ) : (∑ t ∈ range W, a t * power t) = ∑ k, p k*
      ((∑ t ∈ range (b k + weight voter), a t) - (∑ t ∈ range (b k), a t)) := by
    dsimp [power]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro k _
    rw [← (quota_block W (b k) (weight voter) (cap k) a).2.2, mul_sum]
    apply sum_congr rfl; intro t _; split_ifs <;> ring
  refine ⟨?_, ?_, weighted⟩
  · have h := weighted (fun _ => 1); simp only [one_mul, sum_const, card_range, nsmul_eq_mul,
      mul_one,
      Nat.cast_add, add_sub_cancel_left,← sum_mul, mass] at h
    rw [h]
  · intro t; constructor
    · apply sum_nonneg; intro k _; split_ifs <;> simp [hp]
    · rw [← mass]; apply sum_le_sum; intro k _; split_ifs <;> simp [hp]

end MathlibExt.GameTheory.QuotaPivotAverage
