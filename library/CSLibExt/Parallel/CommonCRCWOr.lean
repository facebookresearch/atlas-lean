/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Parallel.CommonCRCWTime

/-!
# Constant-time OR on a common CRCW PRAM

For every `n ≥ 1`, `n` processors of a common CRCW PRAM compute the OR of `n` bits in two rounds.
Each processor reads one bit, and those that read `1` then write it to an output cell that starts
at `0`.

The result is published and is formalized here. This formalization makes no claim of independence
or priority.

## References

* [D. R. Karger, *6.854 Advanced Algorithms: Parallel Algorithms*
  (PRAM, differences in practice)][karger2020parallel] (not read; unverified)
* N. Immerman, *Descriptive Complexity*, Springer, 1999, Chapter 5 (not read; unverified)
-/

public section

namespace Cslib.Parallel.PRAM

/-- **Constant-time OR on a common CRCW PRAM.** Let $n \ge 1$, let the shared cells
$0, \dots, n - 1$ hold the input bits $b_0, \dots, b_{n-1}$, and let cell $n$, the output cell,
hold $0$. On a common CRCW PRAM whose words are bits, the following schedule on $n$ processors has
a run of parallel time $2$, whatever $n$ is. In the first round each processor $i$ reads $b_i$ into
its register $0$. In the second round each processor whose register $0$ holds $1$ writes this bit to
the output cell, and the others make no write. At the end the output cell holds $1$ if and only if
some $b_i$ is $1$.

The registers and the other cells may hold any bits at the start. The schedule uses no local
primitive, so the machine may have any set of them.

Source: [D. R. Karger, *6.854 Advanced Algorithms: Parallel Algorithms*
(PRAM, differences in practice)][karger2020parallel] (not read; unverified). -/
theorem exists_commonCRCWRun_or {I : Type*} (eval : I → (ℕ → Bool) → ℕ → Bool) {n : ℕ}
    (hn : 0 < n) (mem : ℕ → Bool) (regs : Fin n → ℕ → Bool) (hmem : mem n = false) :
    ∃ (out : ℕ → Bool) (final : Fin n → ℕ → Bool) (work : ℕ),
      CommonCRCWRun eval
        [fun i _ => some (.read i 0), fun _ r => if r 0 then some (.write 0 n) else none]
        mem regs out final 2 work ∧
      (out n = true ↔ ∃ i : Fin n, mem i = true) := by
  -- The writes of the second round, in which register `0` of processor `i` holds `mem i`.
  let s : PramProg Bool n :=
    { readAddr := fun _ => 0
      compute := fun i _ => mem i
      writeAddr := fun i => if mem i then some n else none }
  -- Every writer writes `true`, so the common write rule allows this round.
  have hs {i : Fin n} {a : ℕ} (hi : i ∈ writers s a) : mem i = true := by
    by_contra h
    simp [writers, s, h] at hi
  have legal (m : ℕ → Bool) : CommonLegal m s :=
    fun _ i hi j hj => (hs hi).trans (hs hj).symm
  refine ⟨_, _, _, .cons rfl (by simp [CommonLegal, writers])
    (.cons (writes := s) ?_ (legal _) (.nil hn _ _)), fun h => ?_, fun ⟨i, hi⟩ => ?_⟩
  · simp only [s, PramProg.mk.injEq, true_and]
    constructor <;> funext i <;> by_cases h : mem i <;> simp [h]
  · by_contra hno
    rw [stepCRCW_of_no_writer _ fun i => by simpa [s] using fun hi => hno ⟨i, hi⟩,
      stepCRCW_of_no_writer _ (by simp), hmem] at h
    exact Bool.false_ne_true h
  · rw [stepCRCW_of_common _ (legal _) (i := i) (by simp [s, hi])]
    exact hi

end Cslib.Parallel.PRAM
