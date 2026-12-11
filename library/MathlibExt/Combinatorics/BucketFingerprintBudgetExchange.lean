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
# Bit budgets for bucket fingerprints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan uses finite
hash values to control collisions. The model here charges one independent fingerprint comparison
per exposed query and treats the total number of stored bits as fixed.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BucketFingerprintBudgetExchange
open Finset
variable {I : Type*} [Fintype I]

/-- **Expected false-match weight.** Class $i$ has exposure $w_i$ and compares a
fingerprint of $k_i$ independent fair bits to an unrelated one. Conditional on exposure
the probability of a match is $2^{-k_i}$. The score is additive across classes, so no
independence of their exposure events is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan discusses
static hash addresses and collision probabilities. This objective models additional fingerprint
comparisons with a per-class bit allocation. -/
noncomputable def cost (w : I → ℝ) (k : I → ℕ) := ∑ i,w i*(1/2:ℝ)^(k i)

/-- **Marginal value of one additional bit.** A class already assigned $k$ bits saves
half its remaining false-match weight when one more bit is allocated. Positive exposure
makes this marginal strictly decrease; zero exposure is allowed throughout the comparison.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. The source counts
collisions in finite ranges. The geometric marginal here uses a fresh fair comparison bit for
each doubling of the range. -/
noncomputable def gain (w : ℝ) (k : ℕ) := w*(1/2:ℝ)^(k+1)

/-- **Local exchange certificate for a global bit budget.** For nonnegative exposures,
let a nonnegative threshold price separate the marginal values of all still available
bits from those of the last bits already taken in nonempty classes. Any competing allocation
has cost at least the incumbent cost plus the price times the signed difference of their
total bit budgets. In particular the incumbent minimizes cost at equal budget. Such a price
exists exactly when no transfer from a nonempty class would have a strictly larger receiving
marginal than its deleted marginal. The criterion permits ties and empty classes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan's static
dictionary uses one address length. This discrete global certificate for a separable fingerprint
budget is an additional optimization result. -/
theorem certificate (w : I → ℝ) (nn : ∀ i, 0 ≤ w i) (k : I → ℕ) :
    let separates := fun t : ℝ ↦ 0 ≤ t ∧ (∀ i,gain (w i) (k i) ≤ t) ∧
      ∀ i,0 < k i → t ≤ gain (w i) (k i-1)
    ((∃ t,separates t) ↔ ∀ i j,0 < k j → gain (w i) (k i) ≤ gain (w j) (k j-1)) ∧
      ∀ t,separates t → ∀ l : I → ℕ,cost w k+t*((∑ i,(k i:ℝ))-(∑ i,(l i:ℝ))) ≤ cost w l := by
  classical
  intro separates
  constructor
  · constructor
    · rintro ⟨t,_,hi,lo⟩ i j pos; exact (hi i).trans (lo j pos)
    · intro h
      let vals := insert (0:ℝ) (univ.image (fun i ↦ gain (w i) (k i)))
      let ne : vals.Nonempty := ⟨0,mem_insert_self ..⟩
      refine ⟨vals.max' ne,le_max' _ _ (mem_insert_self ..),fun i ↦ le_max' _ _ ?_,?_⟩
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
      · intro j pos; apply max'_le; intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact mul_nonneg (nn j) (by positivity)
        · obtain ⟨i,_,rfl⟩ := mem_image.mp ha; exact h i j pos
  · intro t ht l
    let f := fun i (a : ℕ) ↦ w i*(1/2:ℝ)^a
    have step i a : f i (a+1)=f i a-gain (w i) a := by dsimp [f,gain]; rw [pow_succ]; ring
    have anti i : Antitone (gain (w i)) := by
      intro a b le; exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ le)) (nn i)
    have localBound i (a : ℕ) : f i (k i)+t*((k i:ℝ)-a) ≤ f i a := by
      rcases le_total (k i) a with h|h
      · induction a,h using Nat.le_induction with
        | base => simp
        | succ a h ih => rw [step,Nat.cast_succ]; have le := (anti i h).trans (ht.2.1 i); linarith
      · have down (b : ℕ) (h : b ≤ k i) : f i b ≥ f i (k i)+t*((k i:ℝ)-b) := by
          induction h using Nat.decreasingInduction with
          | self => simp
          | of_succ j hj ih =>
            have le := (ht.2.2 i (by omega)).trans (anti i (show j ≤ k i-1 by omega))
            rw [step,Nat.cast_succ] at ih; linarith
        exact down a h
    have bound := sum_le_sum (s := univ) (fun i _ ↦ localBound i (l i))
    simpa only [cost,← sum_sub_distrib,mul_sum,← sum_add_distrib,f] using bound

end MathlibExt.Combinatorics.BucketFingerprintBudgetExchange
