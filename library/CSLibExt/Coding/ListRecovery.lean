/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.Card

/-!
# List recovery of finite codes

List recovery bounds the number of codewords consistent with coordinate lists at a specified
fraction of coordinates. The bound is information-theoretic and imposes no decoding algorithm.

## References

* Takashi Yamakawa and Mark Zhandry, *Verifiable Quantum Advantage without Structure*,
  Journal of the ACM 71(3), 2024, Section 4.1, “List recovery”.
-/

@[expose] public section

namespace Cslib.CodingTheory

open Finset

variable {ι 𝔸 : Type*} [Fintype ι] [DecidableEq 𝔸]

/-- **List-recoverable code.** A finite code `C` on a finite coordinate type `ι` is
`(ζ, ℓ, L)`-list recoverable if for every family of lists `S i` of cardinality at most `ℓ`,
at most `L` codewords agree with the lists at at least `(1 - ζ) * |ι|` coordinates. The
integer agreement count is compared with this real threshold. The usual error fraction is in
`[0, 1]`; the formula is defined for all real `ζ`. At length zero every word qualifies.
This is the information-theoretic definition of Yamakawa and Zhandry, Section 4.1. -/
noncomputable def IsListRecoverable (C : Finset (ι → 𝔸)) (ζ : ℝ) (ℓ L : ℕ) : Prop :=
  ∀ S : ι → Finset 𝔸, (∀ i, (S i).card ≤ ℓ) →
    (C.filter fun c => (1 - ζ) * (Fintype.card ι : ℝ) ≤
      ((univ.filter fun i => c i ∈ S i).card : ℝ)).card ≤ L

/-- **Natural agreement threshold.** Comparing the agreement count with a real threshold is
exactly equivalent to comparing it with the least natural number at least that threshold. -/
theorem isListRecoverable_iff_ceil (C : Finset (ι → 𝔸)) (ζ : ℝ) (ℓ L : ℕ) :
    IsListRecoverable C ζ ℓ L ↔
      ∀ S : ι → Finset 𝔸, (∀ i, (S i).card ≤ ℓ) →
        (C.filter fun c => ⌈(1 - ζ) * (Fintype.card ι : ℝ)⌉₊ ≤
          (univ.filter fun i => c i ∈ S i).card).card ≤ L := by
  simp only [IsListRecoverable, Nat.ceil_le]

/-- **Zero-error list recovery.** At error fraction zero the qualifying words are precisely the
codewords whose symbol belongs to its list at every coordinate, including for empty words. -/
theorem isListRecoverable_zero_iff (C : Finset (ι → 𝔸)) (ℓ L : ℕ) :
    IsListRecoverable C 0 ℓ L ↔
      ∀ S : ι → Finset 𝔸, (∀ i, (S i).card ≤ ℓ) →
        (C.filter fun c => ∀ i, c i ∈ S i).card ≤ L := by
  rw [isListRecoverable_iff_ceil]
  simp only [sub_zero, one_mul, Nat.ceil_natCast]
  have h (c : ι → 𝔸) (S : ι → Finset 𝔸) :
      Fintype.card ι ≤ (univ.filter fun i => c i ∈ S i).card ↔ ∀ i, c i ∈ S i := by
    rw [← card_univ]
    constructor
    · intro hcard i
      have heq := eq_of_subset_of_card_le (filter_subset (fun i => c i ∈ S i) univ) hcard
      have hi : i ∈ univ.filter (fun j => c j ∈ S j) := heq.symm ▸ mem_univ i
      exact (mem_filter.mp hi).2
    · intro hmem
      rw [filter_true_of_mem fun i _ => hmem i]
  simp only [h]

end Cslib.CodingTheory
