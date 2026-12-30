/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositions
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Total symmetric valley depth over compositions with a fixed number of parts

For `k > 3`, this module sums the depths by position and applies
`sum_symmetricTriple_compositions_length`, which gives the binomial coefficient in the total
depth formula, with the depth as the weight of the valley's outer and middle parts.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 4(a).
-/

namespace MetaMathlibExt

open Finset

private theorem valleyDepth_positions (l : List ℕ) :
    symmetricValleyDepthSum l = ∑ i ∈ range (l.length - 2),
      match l.drop i with
      | a :: b :: c :: _ => if a = c then a - b else 0
      | _ => 0 := by
  induction l with
  | nil => simp [symmetricValleyDepthSum]
  | cons a l ih =>
    rcases l with _ | ⟨b, _ | ⟨c, t⟩⟩
    · simp [symmetricValleyDepthSum]
    · simp [symmetricValleyDepthSum]
    rw [show (a :: b :: c :: t).length - 2 = (b :: c :: t).length - 2 + 1 by simp,
      sum_range_succ', symmetricValleyDepthSum, ih]
    simp only [List.drop_zero, List.drop_succ_cons]
    by_cases hac : a = c
    · subst c
      by_cases hba : b < a
      · simp [hba, Nat.add_comm]
      · simp [hba, Nat.sub_eq_zero_of_le (by omega : a ≤ b)]
    · simp [hac]

@[expose] public section

/-- **Total depth of symmetric valleys over compositions with $k > 3$ parts.** For natural
numbers $n$ and $k$ with $k > 3$, the sum, over all compositions $c$ of $n$ with exactly $k$
parts, of the total depth of the symmetric valleys of the sequence of parts of $c$ equals
$$(k-2) \sum_{m=1}^{\lfloor (n-k+1)/3 \rfloor} \sum_{b=m+1}^{\lfloor (n-m-(k-3))/2 \rfloor}
\binom{n-2b-m-1}{k-4}(b-m),$$
where a difference of natural numbers that would be negative is read as $0$.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 4(a) (`integers-2026-A65-thm-4`). -/
public theorem symmetricValleyDepthSum_compositions_length (n k : ℕ) (hk : 3 < k) :
    ∑ c ∈ Finset.univ.filter (fun c : Composition n => c.length = k),
        symmetricValleyDepthSum c.blocks =
      (k - 2) * ∑ m ∈ Finset.Icc 1 ((n - k + 1) / 3),
        ∑ b ∈ Finset.Icc (m + 1) ((n - m - (k - 3)) / 2),
          (n - 2 * b - m - 1).choose (k - 4) * (b - m)
    := by
  refine (sum_congr rfl fun c _ => valleyDepth_positions c.blocks).trans
    ((sum_symmetricTriple_compositions_length (fun b m => b - m) n k hk).trans ?_)
  rw [sum_sigma', sum_sigma']
  congr 1
  refine (sum_subset (fun p hp => ?_) fun p hp hp' => ?_).symm
  all_goals simp only [mem_sigma, mem_Icc] at *
  · omega
  · rw [show p.2 - p.1 = 0 by omega, mul_zero]

end

end MetaMathlibExt
