/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Tag-order inversions under adjacent block interchanges

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words indexed by coordinates, pp. 132–134. Vadhan uses indexed codewords. The
block-interchange model, recovery theorem and variable-width obstruction are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FixedLeftBlockInterchangeAudit
open Finset

/-- **Probability that an adjacent block interchange reverses two named tags.**
For $i<j$, tag $i$ must be in the left block and tag $j$ in the right one. The parameter
$a$ is the start, $k$ the fixed left length, and $c$ the last site of the right block. Only
valid moves with positive right length contribute. For the probability interpretation,
$w(a,c)$ is the nonnegative probability of the single move $(a,c)$ on $a+k≤c<n$. These moves
are mutually exclusive, and any remaining probability is assigned to no change. A no-change
outcome gives zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words indexed by coordinates, pp. 132–134. Vadhan indexes words by positions. The two-tag
readout for a block interchange is defined here. -/
def audit (n k : ℕ) (w : ℕ → ℕ → ℝ) (i j : ℕ) := ∑ a ∈ range (i+1),
  if i < a+k ∧ a+k ≤ j then ∑ c ∈ range n,if j ≤ c then w a c else 0 else 0

/-- **A fixed positive left width makes every nontrivial move identifiable.**
For words of length $n$ with distinct position tags, pair inversion readings determine the
whole move table on $a+k\le c<n$. Conversely only these cells can affect the readings. If
the left block length is not fixed, equal mixtures of two different moves on three sites
can have the same pair-order probabilities as another such mixture.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words indexed by coordinates, pp. 132–134. Vadhan defines indexed words. The triangular
inversion for a fixed left block and the three-site obstruction are proved here. -/
theorem recover (n k : ℕ) (width : 0 < k) (u v : ℕ → ℕ → ℝ) :
    ((∀ i j,i < j → j < n → audit n k u i j=audit n k v i j) ↔
      ∀ a c,a+k ≤ c → c < n → u a c=v a c) ∧
      ∃ p q : Fin 3 → Fin 3 → ℕ, (∀ i j,p i j+q i j=
        (if (i:ℕ)=0 ∧ 1 ≤ (j:ℕ) then 1 else 0)+(if (i:ℕ)=1 ∧ (j:ℕ)=2 then 1 else 0)) ∧
        (∀ i j,p i j=if (i:ℕ) < 2 ∧ (j:ℕ)=2 then 1 else 0) ∧
        (∀ i j,q i j=if (i:ℕ)=0 ∧ (j:ℕ)=1 then 1 else 0) := by
  classical
  let tail := fun (w : ℕ → ℕ → ℝ) a j ↦ ∑ c ∈ range n,if j ≤ c then w a c else 0
  constructor
  · constructor
    · intro h
      have tails (a : ℕ) : ∀ j,a+k ≤ j → tail u a j=tail v a j := by
        induction a using Nat.strong_induction_on with
        | ind a ih =>
          intro j cap; by_cases endJ : j < n
          · have e := h a j (by omega) endJ; dsimp only [audit] at e
            rw [sum_range_succ,sum_range_succ,ite_eq_left ⟨by omega,cap⟩,
              ite_eq_left ⟨by omega,cap⟩] at e
            have rest : (∑ b ∈ range a,if a < b+k ∧ b+k ≤ j then tail u b j else 0)=
                ∑ b ∈ range a,if a < b+k ∧ b+k ≤ j then tail v b j else 0 := by
              apply sum_congr rfl; intro b hb; split_ifs with yes
              · exact ih b (mem_range.mp hb) j yes.2
              · rfl
            change _+tail u a j=_+tail v a j at e; rw [rest,add_right_inj] at e; exact e
          · have none c (hc : c∈range n) : ¬j ≤ c := by have := mem_range.mp hc; omega
            dsimp [tail]; apply sum_congr rfl; intro c hc; simp [none c hc]
      intro a c cap cn
      have diff w : tail w a c-tail w a (c+1)=w a c := by
        dsimp [tail]; rw [← sum_sub_distrib,sum_eq_single c]
        · simp
        · intro b _ ne; split_ifs <;> first | omega | ring
        · intro notMem; exact (notMem (mem_range.mpr cn)).elim
      rw [← diff u,← diff v,tails a c cap,tails a (c+1) (by omega)]
    · intro h i j _ _; apply sum_congr rfl; intro a _; split_ifs with yes
      · apply sum_congr rfl; intro c hc; split_ifs with inside
        · exact h _ _ (yes.2.trans inside) (mem_range.mp hc)
        · rfl
      · rfl
  · refine ⟨fun i j ↦ if (i:ℕ)<2 ∧ (j:ℕ)=2 then 1 else 0,
      fun i j ↦ if (i:ℕ)=0 ∧ (j:ℕ)=1 then 1 else 0,?_,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
    intro i j; fin_cases i <;> fin_cases j <;> decide

end MathlibExt.InformationTheory.FixedLeftBlockInterchangeAudit
