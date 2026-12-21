/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.MultilevelConcatenation
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Cslib.CodingTheory Cslib.CodingTheory.MultilevelConcatenation

namespace CSLibExtTest.Coding.MultilevelConcatenation

private abbrev K := ZMod 2

-- Level zero transmits only in block zero; level one repeats its symbol in both blocks.
private def out (i : Fin 2) : K →ₗ[K] (Fin 2 → K) :=
  LinearMap.pi fun b ↦ if b = 0 ∨ i = 1 then LinearMap.id else 0

-- The two generators are 111 and 011. Their sum 100 realizes the inner distance 1,
-- but the outer repetition prevents that one-symbol cancellation in every active block.
private def atBit (i : Fin 2) : (Fin 2 → K) →ₗ[K] K := LinearMap.proj i

private def inn : (Fin 2 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.pi fun a ↦ if a = 0 then atBit 0 else atBit 0 + atBit 1

private lemma inj_inn : Function.Injective inn := by
  have h : ∀ x y : Fin 2 → K, inn x = inn y → x = y := by decide +kernel
  exact fun _ _ ↦ h _ _

private lemma tail_exact (i : Fin 2) : (tailCode inn i).minDist = (i.val + 1 : ℕ) := by
  have lb : ∀ (j : Fin 2) (v : Fin 2 → K), (∀ l < j, v l = 0) → inn v ≠ 0 →
      j.val + 1 ≤ hammingNorm (inn v) := by decide +kernel
  have ub : ∀ j : Fin 2, ∃ v : Fin 2 → K,
      (∀ l < j, v l = 0) ∧ inn v ≠ 0 ∧ hammingNorm (inn v) = j.val + 1 := by decide +kernel
  rw [LinearCode.minDist_eq_minWeight]
  apply le_antisymm
  · obtain ⟨v, hv, hn, hw⟩ := ub i
    have hm : inn v ∈ tailCode inn i := by
      exact ⟨v, (Submodule.mem_iInf _).mpr (fun j ↦ hv j.val j.property), rfl⟩
    exact (LinearCode.minWeight_le hm hn).trans_eq (congrArg ((↑) : ℕ → ℕ∞) hw)
  · apply LinearCode.le_minWeight_iff.mpr
    rintro _ ⟨v, hv, rfl⟩ hn
    have hpre : ∀ l < i, v l = 0 := fun l hl ↦ (Submodule.mem_iInf _).mp hv ⟨l, hl⟩
    exact_mod_cast lb i v hpre hn

private lemma distance_exact : LinearCode.minDist (encode out inn).range = 3 := by
  rw [LinearCode.minDist_eq_minWeight]
  have h : ∀ m : Fin 2 → K, encode out inn m ≠ 0 → 3 ≤ hammingNorm (encode out inn m) :=
    by decide +kernel
  apply le_antisymm
  · let m : Fin 2 → K := ![1, 0]
    have hm : encode out inn m ≠ 0 := by decide +revert +kernel
    have hw : hammingNorm (encode out inn m) = 3 := by decide +revert +kernel
    have hle := LinearCode.minWeight_le (LinearMap.mem_range_self (encode out inn) m) hm
    simpa only [hw, Nat.cast_ofNat] using hle
  · apply LinearCode.le_minWeight_iff.mpr
    rintro _ ⟨m, rfl⟩ hm
    exact_mod_cast h m hm

-- Two one-bit messages in six scalar coordinates give dimension two and rate one third.
example : (Module.finrank K (encode out inn).range : ℝ) / 6 = 1 / 3 := by
  have h : ∀ i (x y : K), out i x = out i y → x = y := by decide +kernel
  have he := (finrank_rate out inn (fun i _ _ ↦ h i _ _) inj_inn).1
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.nsmul_eq_mul, mul_one] at he
  rw [he]; norm_num

-- Instantiate the first-level bound with the exact outer and inner distance profiles.
example : (1 : ℕ∞) ≤ LinearCode.minDist (encode out inn).range := by
  let d (i : Fin 2) := i.val + 1
  have ho : ∀ i (m : K), m ≠ 0 → d i ≤ hammingNorm (out i m) := by decide +kernel
  have h := designedDistance out inn (by decide) d d inj_inn ho (fun i ↦ (tail_exact i).ge)
  exact (show (1 : ℕ∞) = ((Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
    (fun i ↦ d i * d i) : ℕ) : ℕ∞) by dsimp only [d]; decide +kernel).le.trans h

/-- **Strictness for binary two-level concatenation.** Two one-bit outer messages, each
encoded into two binary positions, and a common injective two-input, three-output binary
linear encoder give a code of distance three. At levels zero and one, respectively, the
nonzero outer words have weights one and two, and the exact inner tail distances are one
and two. Thus the smaller product is one, not the true distance three.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12(3), p. 198. The exercise asks for equality
whereas its hint targets a lower bound. This two-level binary test is constructed here: the
minimum of the products of exact component distances is one, but the concatenated distance is
three. -/
public theorem strict_product_example :
    ∃ (outer : Fin 2 → ZMod 2 →ₗ[ZMod 2] (Fin 2 → ZMod 2))
      (inner : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2)), Function.Injective inner ∧
      (∀ i m, m ≠ 0 → hammingNorm (outer i m) = i.val + 1) ∧
      (∀ i, (tailCode inner i).minDist = (i.val + 1 : ℕ)) ∧
      LinearCode.minDist (encode (F := ZMod 2) (M := fun _ : Fin 2 ↦ ZMod 2)
        (A := fun _ ↦ ZMod 2) outer inner).range = 3 := by
  refine ⟨out, inn, inj_inn, ?_, tail_exact, distance_exact⟩
  decide +kernel

end CSLibExtTest.Coding.MultilevelConcatenation
