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
# Inspection order near vote stopping boundaries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Proposition 2.22, pp. 22–23. Vadhan analyzes amplification by independent repetitions and
a majority decision. The early stopping costs and the swap identity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.TwoBoundaryVoteInspection
open Finset

/-- **Cost of reading one more vote.** The remaining positive and negative quotas
specify how many answers of each kind would stop the procedure. At a live state pay
$c$ for a vote with positive probability $p$. A zero quota stops immediately, even if
an additional vote is listed. The continuation returns its own expected cost.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Proposition 2.22, pp. 22–23. Vadhan amplifies a decision by taking a majority of
independent repetitions. This inspection rule stops on either decisive quota. -/
noncomputable def readVote (p c : ℝ) (F : ℕ → ℕ → ℝ) (a b : ℕ) :=
  if a=0 ∨ b=0 then 0 else c+p*F (a-1) b+(1-p)*F a (b-1)

/-- **Two boundary masses determine the entire swap premium.** Let a finite
random prefix specify the residual positive and negative quotas. Swap two independent
votes of success probabilities $p,q$ and inspection costs $c,d$, followed by the same
arbitrary continuation, which vanishes at stopped states. The expected cost in the
original order minus the swapped cost equals the mass of live states needing just one
positive times $qc-pd$, plus the mass needing just one negative times $(1-q)c-(1-p)d$.
The two masses can overlap. The formula is algebraic for any real weights; prefix
probabilities, nonnegative costs and probabilities in the unit interval give its cost
interpretation. The same suffix cost is used for both inspection orders.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Proposition 2.22, pp. 22–23. Vadhan analyzes independent repetition with majority voting.
The two-boundary inspection premium is proved here. -/
theorem swap {X : Type*} [Fintype X] (w : X → ℝ) (a b : X → ℕ) (p q c d : ℝ)
    (F : ℕ → ℕ → ℝ) (stopA : ∀ j, F 0 j = 0) (stopB : ∀ i, F i 0 = 0) :
    let before := fun x ↦ readVote p c (readVote q d F) (a x) (b x)
    let after := fun x ↦ readVote q d (readVote p c F) (a x) (b x)
    let A := ∑ x,if a x=1 ∧ 0 < b x then w x else 0
    let B := ∑ x,if b x=1 ∧ 0 < a x then w x else 0
    let gain := A*(q*c-p*d)+B*((1-q)*c-(1-p)*d)
    (∑ x,w x*before x)-(∑ x,w x*after x)=gain ∧
      ((∑ x,w x*before x) ≤ ∑ x,w x*after x ↔ gain ≤ 0) := by
  intro before after A B gain
  have localCost i j : readVote p c (readVote q d F) i j-readVote q d (readVote p c F) i j=
      (if i=1 ∧ 0 < j then q*c-p*d else 0)+(if j=1 ∧ 0 < i then (1-q)*c-(1-p)*d else 0) := by
    cases i with
    | zero => simp [readVote]
    | succ i =>
      cases j with
      | zero => simp [readVote]
      | succ j => rcases i with _|i <;> rcases j with _|j <;> simp [readVote,stopA,stopB] <;> ring
  have weighted x : w x*before x-w x*after x=
      (if a x=1 ∧ 0 < b x then w x else 0)*(q*c-p*d)+
      (if b x=1 ∧ 0 < a x then w x else 0)*((1-q)*c-(1-p)*d) := by
    rw [← mul_sub]; dsimp only [before,after]; rw [localCost]; split_ifs <;> ring
  have eq : (∑ x,w x*before x)-(∑ x,w x*after x)=gain := by
    rw [← sum_sub_distrib]; simp_rw [weighted,sum_add_distrib,← sum_mul]; rfl
  exact ⟨eq,by rw [← eq,sub_nonpos]⟩

end MathlibExt.Probability.TwoBoundaryVoteInspection
