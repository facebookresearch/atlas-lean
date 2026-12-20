/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.Hadamard

/-!
# Self-orthogonality of two binary codes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.32(1)–(2), p. 50. The exercise asks for
self-orthogonality for an even number of copies of one bit and for the Hadamard code. Repetition is
characterized in both directions and the Hadamard claim is corrected at orders one and two.
-/

public section

namespace Cslib.CodingTheory

open LinearCode Matrix Finset

/-- **Self-orthogonality of repetition.** For binary words on $n$ positions, the span of the
constant all-ones word lies in its Euclidean dual exactly when $n$ is even.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.32(1), p. 50, for even lengths. This result
also gives the converse. -/
theorem repetition_le_dual_iff (n : ℕ) :
    let G : Matrix Unit (Fin n) (ZMod 2) := fun _ _ ↦ 1
    ofGenerator G ≤ (ofGenerator G).dual ↔ Even n := by
  intro G
  rw [dual_ofGenerator, ofGenerator_le_ofParityCheck_iff, ← ZMod.natCast_eq_zero_iff_even]
  have entry (i j : Unit) : (G * Gᵀ) i j = (n : ZMod 2) := by
    rw [Matrix.mul_apply]
    change ∑ _ : Fin n, (1 : ZMod 2) * 1 = n
    simp
  constructor
  · intro h
    rw [← entry () (), h]; rfl
  · intro h
    ext i j; exact (entry i j).trans h

private lemma hadamard_gram_zero {m : ℕ} (hm : 3 ≤ m) :
    Hadamard.generator m * (Hadamard.generator m)ᵀ = 0 := by
  ext i j
  have hk : ∃ k : Fin m, k ∉ ({i,j} : Finset (Fin m)) := by
    by_contra! h
    have hu := eq_univ_of_forall h
    have hc : ({i,j} : Finset (Fin m)).card ≤ 2 := card_le_two
    rw [hu, card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨k,hk⟩ := hk
  have hik : i ≠ k := fun h ↦ hk (by simp [h])
  have hjk : j ≠ k := fun h ↦ hk (by simp [h])
  let flip (x : Fin m → ZMod 2) := x + Pi.single k 1
  change ∑ x : Fin m → ZMod 2, x i * x j = 0
  refine sum_ninvolution (f := fun x : Fin m → ZMod 2 ↦ x i * x j) flip ?_ ?_
    (fun x ↦ mem_univ _) ?_
  · intro x
    simp only [flip, Pi.add_apply, Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk, add_zero]
    exact (by decide : ∀ z : ZMod 2, z + z = 0) _
  · intro x _ h
    have h' := congrFun h k
    simp [flip] at h'
  · intro x
    ext l
    by_cases h : l = k
    · subst l
      simp [flip, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
    · simp [flip, Pi.single_eq_of_ne h]

/-- **Self-orthogonality of the homogeneous Hadamard code.** Every two codewords have zero
binary inner product precisely for orders $m=0$ or $m\ge3$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.32(2), p. 50. The exercise asks for Hadamard
self-orthogonality without restricting the positive order. Here the homogeneous code fails the
test at orders one and two; it passes at every order at least three and also at order zero,
where the code is zero. -/
theorem hadamard_le_dual_iff (m : ℕ) :
    Hadamard.code m ≤ (Hadamard.code m).dual ↔ m = 0 ∨ 3 ≤ m := by
  rw [Hadamard.code, dual_ofGenerator, ofGenerator_le_ofParityCheck_iff]
  constructor
  · intro h
    by_contra! hn
    have hsmall : m = 1 ∨ m = 2 := by omega
    rcases hsmall with rfl | rfl
    · exact (by decide +kernel : Hadamard.generator 1 * (Hadamard.generator 1)ᵀ ≠ 0) h
    · exact (by decide +kernel : Hadamard.generator 2 * (Hadamard.generator 2)ᵀ ≠ 0) h
  · rintro (rfl | h)
    · ext i; exact i.elim0
    · exact hadamard_gram_zero h

end Cslib.CodingTheory
