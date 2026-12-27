/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Suffix certificates for forward bucket spill

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary construction, pp. 66–67. The source stores each key at its single hash
address and bounds the probability of a collision; it has no overflow model. The spill recursion
is the Lindley recursion, and the suffix characterization is its classical solution as a maximum
of suffix sums (not read; unverified).
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ForwardProbingSuffixOverflow
open Finset

/-- **Forward spill.** At bucket $i$, add the keys whose addresses are $i$ to the keys
forwarded from smaller addresses. Keep as many as the local capacity allows. The remainder
moves one step to the right; there is no wraparound or backward placement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary construction, pp. 66–67. Vadhan stores at a single hash address. This
one-way scan instead resolves collisions by forwarding surplus keys. -/
def spill (arr cap : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => spill arr cap n + arr n - cap n

/-- **Work on a suffix.** Add the indicated loads or capacities from bucket $j$ up to but
not including $n$. For $j=n$ the suffix is empty. The prefix-difference notation is used
only with $j≤n$ in the statements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary construction, pp. 66–67. The source's static dictionary does not
aggregate consecutive overflow. This interval total is local. -/
def suffix (v : ℕ → ℕ) (j n : ℕ) := (∑ i ∈ range n,v i)-(∑ i ∈ range j,v i)

private lemma extend (v : ℕ → ℕ) {j n : ℕ} (h : j ≤ n) :
    suffix v j (n+1) = suffix v j n + v n := by
  have le : (∑ i ∈ range j,v i) ≤ ∑ i ∈ range n,v i :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ ↦ Nat.zero_le _)
  simp only [suffix,sum_range_succ]; omega

/-- **Sharp suffix-overload certificate.** In a finite forward table of variable capacities,
the spill after the final bucket is the least extra storage $s$ such that every suffix's
arrivals fit its own capacity plus $s$. Moreover one suffix attains the spill as its excess
of arrivals over capacity. This is a finite deterministic storage statement, not an expected
probe bound under a random hash function.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary construction, pp. 66–67. The source stores each key at its single hash
address and bounds the probability of a collision; it has no overflow model. The statement is the
Lindley recursion's classical solution as a maximum of suffix sums, the empty suffix included
(not read; unverified).
-/
theorem certificate (arr cap : ℕ → ℕ) (n : ℕ) :
    (∀ s, spill arr cap n ≤ s ↔ ∀ j ≤ n, suffix arr j n ≤ suffix cap j n+s) ∧
      ∃ j ≤ n, spill arr cap n = suffix arr j n - suffix cap j n := by
  have dual (k : ℕ) : ∀ s, spill arr cap k ≤ s ↔ ∀ j ≤ k, suffix arr j k ≤ suffix cap j k+s := by
    induction k with
    | zero => simp [spill,suffix]
    | succ k ih =>
      intro s; constructor
      · intro h j le; by_cases same : j=k+1
        · simp [same,suffix]
        · have jle : j ≤ k := by omega
          have q := (ih (spill arr cap k)).mp le_rfl j jle
          rw [extend arr jle,extend cap jle]; simp only [spill] at h; omega
      · intro h; have last := h k (by omega)
        have a : arr k ≤ cap k+s := by simpa [suffix,sum_range_succ] using last
        have prior := (ih (cap k+s-arr k)).mpr (by
          intro j hj; have z := h j (by omega); rw [extend arr hj,extend cap hj] at z; omega)
        simp only [spill]; omega
  refine ⟨dual n,?_⟩
  by_cases z : spill arr cap n=0
  · exact ⟨n,le_rfl,by simp [z,suffix]⟩
  · have fail : ¬∀ j ≤ n, suffix arr j n ≤ suffix cap j n+(spill arr cap n-1) := by
      rw [← dual]; omega
    push Not at fail; obtain ⟨j,hj,excess⟩ := fail
    have bound := (dual n (spill arr cap n)).mp le_rfl j hj; exact ⟨j,hj,by omega⟩

end MathlibExt.Combinatorics.ForwardProbingSuffixOverflow
