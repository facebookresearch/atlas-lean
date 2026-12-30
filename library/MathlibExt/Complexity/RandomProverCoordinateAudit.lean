/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Auditing a randomly selected role of a joint prover -/

@[expose] public section
namespace ProverAudit

/-- **Compare one entry of a reported tuple with an independent local response.**
The joint prover sees all questions and writes a tuple of answers. The other prover is told
only the role and its question. Accept when the verifier likes the reported tuple and the
selected answer agrees with that local response. A seed may affect the verifier's test.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.8, p. 164 and Chapter 8 exercises, Exercise 11 with hint, p. 167,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the one-round consistency check
suggested for simulating several provers. -/
def accept {R I Q A : Type*} [DecidableEq A] (asks : R → I → Q) (test : R → (I → A) → Bool)
    (joint : (I → Q) → I → A) (single : I → Q → A) (r : R) (i : I) : Bool :=
  test r (joint (asks r)) && (joint (asks r) i == single i (asks r i))

/-- **The simulation loses at most a factor of the number of roles in rejection probability.**
Let the role set $I$ be finite and nonempty and the seed set $R$ finite. The number of seeds $r$
whose test fails on the local answers $i \mapsto$ `single i (asks r i)` is at most the number of
seed-role pairs $(r, i)$ that `accept` rejects. Moreover, when the joint prover answers each
coordinate with the local strategy, `accept` returns, for every seed and role, the test's verdict
on the local answers. For nonempty $R$ and a uniform draw from $R \times I$ (uniform seed and
independent uniform role), dividing by $|R| \cdot |I|$ gives
$\Pr[\text{audit rejects}] \ge \Pr[\text{local test fails}] / |I|$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.8, p. 164 and Chapter 8 exercises, Exercise 11 with hint, p. 167,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise sketches the random-role
check. This is its finite counting bound, not a formal proof of an equality of interactive
complexity classes. -/
theorem audit {R I Q A : Type*} [Fintype R] [Fintype I] [Nonempty I] [DecidableEq A]
    (asks : R → I → Q) (test : R → (I → A) → Bool) (joint : (I → Q) → I → A)
    (single : I → Q → A) :
    (∑ r, (!(test r (fun i => single i (asks r i)))).toNat) ≤
      ∑ r, ∑ i, (!(accept asks test joint single r i)).toNat ∧
    ∀ r i, accept asks test (fun qs j => single j (qs j)) single r i =
      test r (fun j => single j (asks r j)) := by
  classical
  refine ⟨Finset.sum_le_sum (fun r _ => ?_),fun r i => by simp [accept]⟩
  cases e : test r (fun i => single i (asks r i)) with
  | true => simp
  | false =>
    have bad : ∃ i, accept asks test joint single r i = false := by
      by_contra! good
      have yes (i : I) : accept asks test joint single r i = true := by simpa using good i
      have same : joint (asks r) = fun j => single j (asks r j) := by
        funext j; exact (Bool.and_eq_true_iff.mp (yes j)).2 |> eq_of_beq
      obtain ⟨i⟩ := ‹Nonempty I›; have ok := (Bool.and_eq_true_iff.mp (yes i)).1
      rw [same,e] at ok; contradiction
    obtain ⟨i,hi⟩ := bad
    have one := Finset.single_le_sum (f := fun j => (!(accept asks test joint single r j)).toNat)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa [hi] using one

end ProverAudit
