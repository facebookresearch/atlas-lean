/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
import Mathlib.FieldTheory.Finite.Basic

/-!
# Duality for full-length Reed–Solomon codes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.8, p. 104. The exercise asks for the dual of a
Reed–Solomon code evaluated on the whole field and for a self-dual consequence. Here the
full-length duality is proved on the same ordered evaluation points, not for arbitrary
shortened codes.
-/

public section

namespace Cslib.CodingTheory.ReedSolomon

open Polynomial LinearCode

variable {F : Type*} [Field F] {q k : ℕ}

private lemma sum_eval_eq_zero [Fintype F] (p : F[X]) (hp : p.natDegree < Fintype.card F - 1) :
    ∑ x : F, p.eval x = 0 := by
  simp_rw [eval_eq_sum_range' hp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one F i (Finset.mem_range.mp hi), mul_zero]

/-- **Dual of a full-length Reed–Solomon code.** Enumerate the $q$ elements of a finite
field in any order. For $0\le k\le q$, the dot-product dual of the evaluation code with
degree bound $\deg f<k$ is the evaluation code on the same points with degree bound
$\deg f<q-k$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.8, p. 104. The exercise asks for this identity
when the evaluation vector enumerates the field. Here the dot-product dual of the
degree-below-$k$ code is proved equal to the degree-below-$(q-k)$ code for $0≤k≤q$, with no
coordinate weights. -/
theorem dual_code_fullLength (α : Fin q ≃ F) (hk : k ≤ q) :
    (code α k).dual = code α (q - k) := by
  let := Fintype.ofEquiv (Fin q) α
  have hcard : Fintype.card F = q := by simpa using Fintype.card_congr α.symm
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_code.mp hv
    apply mem_dual.mpr
    intro w hw
    obtain ⟨s, hs, rfl⟩ := mem_code.mp hw
    change ∑ i : Fin q, p.eval (α i) * s.eval (α i) = 0
    simp_rw [← eval_mul]
    rw [α.sum_comp (fun x ↦ (p * s).eval x)]
    by_cases hp0 : p = 0
    · simp [hp0]
    by_cases hs0 : s = 0
    · simp [hs0]
    apply sum_eval_eq_zero
    rw [natDegree_mul hp0 hs0, hcard]
    have hp' := (natDegree_lt_iff_degree_lt hp0).2 hp
    have hs' := (natDegree_lt_iff_degree_lt hs0).2 hs
    omega
  · have hd := finrank_add_finrank_dual (code α k)
    rw [finrank_code α.injective hk, Fintype.card_fin] at hd
    rw [finrank_code α.injective (Nat.sub_le _ _)]
    omega

end Cslib.CodingTheory.ReedSolomon
