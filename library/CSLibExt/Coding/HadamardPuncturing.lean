/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.Hadamard
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Binary linear codes obtained by puncturing a Hadamard code

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.6, Definition 2.6.2, p. 43, defines the positive-order binary
Hadamard code, including the zero column. Exercise 2.34, p. 50, asks for puncturing and
maximal length without repeated coordinates. The coordinate embeddings and the dimension-zero
case are proved here.
-/

public section

namespace Cslib.CodingTheory.Hadamard

open Module

/-- **Hadamard puncturing for binary linear codes.** Suppose each pair of distinct
coordinates is distinguished by some codeword of a dimension-$k$ binary linear code.
There is an injection of its coordinates into the positions of the order-$k$ Hadamard code
such that restriction along this injection gives exactly the original code.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.34, p. 50, asks for a puncturing when the code
has no repeated coordinate functions. The explicit injection, equality after reindexing and
case $k=0$ are proved here. -/
theorem exists_puncturing {ι : Type*} [Finite ι] (C : LinearCode (ZMod 2) ι)
    (hsep : ∀ i j : ι, i ≠ j → ∃ x ∈ C, x i ≠ x j) :
    let k := finrank (ZMod 2) C
    ∃ e : ι ↪ (Fin k → ZMod 2), (code k).map (LinearMap.funLeft (ZMod 2) (ZMod 2) e) = C := by
  classical
  let _ := Fintype.ofFinite ι
  intro k
  let B := finBasis (ZMod 2) C
  let f (i : ι) (j : Fin k) : ZMod 2 := (B j).val i
  have eval_repr (x : C) (i : ι) : ∑ j, B.repr x j * f i j = x.val i := by
    simpa only [f, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using
      congrArg (fun a : C ↦ a.val i) (B.sum_repr x)
  have hf : Function.Injective f := by
    intro i j h
    by_contra hij
    obtain ⟨x, hx, hne⟩ := hsep i j hij
    exact hne ((eval_repr ⟨x,hx⟩ i).symm.trans (h ▸ eval_repr ⟨x,hx⟩ j))
  refine ⟨⟨f, hf⟩, le_antisymm ?_ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨m, rfl⟩ := mem_code.mp hw
    let c : C := ∑ j, m j • B j
    have he : LinearMap.funLeft (ZMod 2) (ZMod 2) (⟨f,hf⟩ : ι ↪ (Fin k → ZMod 2))
        (encode m) = c.val := by
      funext i
      change m ⬝ᵥ f i = c.val i
      simp [c, dotProduct, f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact he ▸ c.property
  · intro x hx
    let m : Fin k → ZMod 2 := fun j ↦ B.repr ⟨x,hx⟩ j
    exact ⟨encode m, encode_mem_code _, funext (eval_repr ⟨x,hx⟩)⟩

/-- **Length bound without repeated coordinates.** A dimension-$k$ binary linear code
whose coordinate functions are all distinct has length at most $2^k$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.34, p. 50, asks for the maximal-length conclusion.
Here the bound is proved as $2^k$ for a binary code of dimension $k$, including $k=0$. -/
theorem length_le_two_pow_finrank {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι)
    (hsep : ∀ i j : ι, i ≠ j → ∃ x ∈ C, x i ≠ x j) :
    Fintype.card ι ≤ 2 ^ finrank (ZMod 2) C := by
  obtain ⟨e, -⟩ := exists_puncturing C hsep
  exact (Fintype.card_le_of_injective e e.injective).trans_eq (card_positions _)

end Cslib.CodingTheory.Hadamard
