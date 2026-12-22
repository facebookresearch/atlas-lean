/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode

/-!
# Inner parity checks in the dual of a concatenated code

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.9(1), p. 197, asks for $d(C^\perp)\le k+1$ for a
linear concatenation with an $[n,k]_q$ inner code and $k<n$. The single-block parity-check inclusion
and the comparison with the inner dual distance are proved here for general block-constrained
linear codes.
-/

public section

namespace Cslib.CodingTheory.LinearCode

open Matrix Module Finset

variable {F B I : Type*} [Field F] [Fintype B] [Fintype I]

/-- **Embedding an inner parity check.** Let $D\subseteq F^I$ and $C\subseteq F^{B\times I}$
be linear codes. If every $b$-block of every word of $C$ belongs to $D$, then each $u\in D^\perp$
extended by zero outside block $b$ belongs to $C^\perp$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.9(1), p. 197, for the distance claim. The
single-block inclusion here holds for any ambient linear code satisfying this one block
constraint. -/
theorem singleBlock_mem_dual [DecidableEq B] (D : LinearCode F I) (C : LinearCode F (B × I))
    (b : B) (hb : ∀ w ∈ C, (fun j ↦ w (b, j)) ∈ D) {u : I → F} (hu : u ∈ D.dual) :
    (fun z : B × I ↦ if z.1 = b then u z.2 else 0) ∈ C.dual := by
  apply mem_dual.mpr
  intro w hw
  rw [dotProduct, Fintype.sum_prod_type, sum_eq_single b]
  · simpa [dotProduct] using mem_dual.mp hu _ (hb w hw)
  · intro b' _ hne
    simp [hne]
  · simp

private lemma hammingNorm_singleBlock [DecidableEq B] [DecidableEq F] (b : B) (u : I → F) :
    hammingNorm (fun z : B × I ↦ if z.1 = b then u z.2 else 0) = hammingNorm u := by
  simp only [hammingNorm, card_filter, Fintype.sum_prod_type]
  rw [sum_eq_single b]
  · simp
  · intro b' _ hne
    simp [hne]
  · simp

/-- **Dual distance bound for concatenation.** Suppose a length-$n$ inner code $D$ over a finite
field has dimension $k<n$. Let $C$ be a linear code on a nonempty family of $n$-symbol blocks,
with each block taking values in $D$. Then $d(C^\perp)\le d(D^\perp)\le k+1$ with distance
measured in individual field symbols, regardless of dependencies between the blocks.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.9(1), p. 197, for the bound $k+1$ on a
concatenation. The comparison with the inner dual extends to any linear code satisfying the
block constraints. -/
theorem dual_minDist_le_of_inner_blocks [Finite F] [DecidableEq F] [Nonempty B] {n : ℕ}
    (D : LinearCode F (Fin n)) (C : LinearCode F (B × Fin n))
    (hblock : ∀ w ∈ C, ∀ b, (fun j ↦ w (b, j)) ∈ D) (hproper : finrank F D < n) :
    C.dual.minDist ≤ D.dual.minDist ∧ D.dual.minDist ≤ ↑(finrank F D + 1) := by
  have hdim := finrank_add_finrank_dual D
  rw [Fintype.card_fin] at hdim
  have hne : D.dual ≠ ⊥ := by
    intro h
    rw [h] at hdim
    simp at hdim
    omega
  refine ⟨?_, (minDist_le_of_ne_bot hne).trans_eq (by congr 1; omega)⟩
  classical
  let b := Classical.choice ‹Nonempty B›
  rw [minDist_eq_minWeight C.dual, minDist_eq_minWeight D.dual, le_minWeight_iff]
  intro u hu hu₀
  let v (z : B × Fin n) := if z.1 = b then u z.2 else 0
  have hv : v ∈ C.dual := singleBlock_mem_dual D C b (fun w hw ↦ hblock w hw b) hu
  have hv₀ : v ≠ 0 := by
    intro h
    exact hu₀ (funext fun j ↦ by simpa [v] using congrFun h (b, j))
  exact (minWeight_le hv hv₀).trans_eq
    (congrArg (fun t : ℕ ↦ (t : ℕ∞)) (hammingNorm_singleBlock b u))

end Cslib.CodingTheory.LinearCode
