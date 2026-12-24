/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Distinct outputs from a fixed-length deletion burst

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134, for the coding setting (distance by
aligned substitutions). The distinct-output count is due to V. Levenshtein,
*Asymptotically optimum binary code with correction for losses of one or two adjacent bits*,
as stated in C. Schoeny, A. Wachter-Zeh, R. Gabrys and E. Yaakobi, *Codes Correcting a Burst
of Deletions or Insertions*, arXiv:1602.06820v2, §IV, equation (2) (not read; unverified).
Schoeny et al. state the count for binary words whose length is a multiple of the burst length,
in run-count form; the Lean statement covers any alphabet and any word length.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FixedBurstDeletionRuns
open Finset
variable {A : Type*}

/-- **Read a word with one burst removed.** Delete $d$ consecutive positions starting
at $s$ in a word of length $n+d$. The output has length $n$ and the legal starts range
from zero through $n$, inclusive. The auxiliary input function may be extended arbitrarily
beyond its word; the observation reads only actual positions for a legal start.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. The source defines coordinate
disagreement on aligned words. Here removing a block shifts the unremoved suffix. -/
def readBurst (x : ℕ → A) (d n s : ℕ) (i : Fin n) := if i.val<s then x i else x (i.val+d)

/-- **Coincidence criterion for burst starts.** For two legal starts $s\le t$, the
shortened words are identical exactly when each coordinate from $s$ through $t-1$ agrees
with the symbol $d$ places later.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Proposition 5.5 compares decoding
neighborhoods in Hamming distance. The criterion below is for a fixed-length deletion, not
substitutions. -/
theorem coincide (x : ℕ → A) (d n s t : ℕ) (st : s ≤ t) (bound : t ≤ n) :
    readBurst x d n s=readBurst x d n t ↔ ∀ i,s ≤ i → i<t → x i=x (i+d) := by
  constructor
  · intro h i lo hi; have z := congrFun h (⟨i,by omega⟩ : Fin n)
    simpa [readBurst,hi,not_lt.mpr lo] using z.symm
  · intro h; funext i; by_cases lo : i.val<s
    · simp [readBurst,lo,lo.trans_le st]
    · by_cases hi : i.val<t
      · simp [readBurst,lo,hi,h i (le_of_not_gt lo) hi]
      · simp [readBurst,lo,hi]

open Classical in
/-- **Exact number of distinct burst-deletion outputs.** For any alphabet and a finite
word of length $n+d$, the $n+1$ possible starts yield one observation plus one more for each
of the first $n$ positions whose symbol differs from the one $d$ places ahead. This counts
observations rather than scripts, and $d=0$ is allowed.

Sources: V. Levenshtein,
*Asymptotically optimum binary code with correction for losses of one or two adjacent bits*,
as stated in C. Schoeny, A. Wachter-Zeh, R. Gabrys and E. Yaakobi, *Codes Correcting a Burst
of Deletions or Insertions*, arXiv:1602.06820v2, §IV, equation (2) (not read; unverified).
Schoeny et al. state the count for binary words whose length is a multiple of the burst length,
in run-count form; the Lean statement covers any alphabet and any word length.
Background for the coding setting: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. -/
theorem volume (x : ℕ → A) (d n : ℕ) :
    ((range (n+1)).image (readBurst x d n)).card=
      1+((range n).filter (fun i ↦ x i ≠ x (i+d))).card := by
  classical
  have count (k : ℕ) (hk : k ≤ n) : ((range (k+1)).image (readBurst x d n)).card=
      1+((range k).filter (fun i ↦ x i ≠ x (i+d))).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      rw [range_add_one,image_insert]
      conv_rhs => rw [range_add_one,filter_insert]
      by_cases same : x k=x (k+d)
      · have hit : readBurst x d n (k+1) ∈ (range (k+1)).image (readBurst x d n) := by
          apply mem_image.mpr; refine ⟨k,mem_range.mpr (by omega),?_⟩
          exact (coincide x d n k (k+1) (by omega) hk).mpr (fun i hi lo ↦ by
            have e : i=k := by omega
            simpa only [e] using same)
        rw [ite_eq_right (not_not.mpr same),insert_eq_of_mem hit]; exact prev
      · have miss : readBurst x d n (k+1) ∉ (range (k+1)).image (readBurst x d n) := by
          rintro h; obtain ⟨s,hs,e⟩ := mem_image.mp h
          have sl := mem_range.mp hs
          exact same ((coincide x d n s (k+1) (by omega) hk).mp e k (by omega) (by omega))
        have no : k ∉ (range k).filter (fun i ↦ x i ≠ x (i+d)) := by simp
        rw [card_insert_of_notMem miss,ite_eq_left same,card_insert_of_notMem no]; omega
  exact count n le_rfl

end MathlibExt.InformationTheory.FixedBurstDeletionRuns
