/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomidIndexAdd
import MathlibExt.NumberTheory.LexMinimalExtensionMonoidGeneration

/-! # Tests for `MathlibExt.NumberTheory.LexMinimalExtensionMonoidGeneration` -/

namespace MathlibExtTest.LexMinimalExtensionMonoidGeneration

open MetaMathlibExt

private theorem const_isLexMinimalExtensionOf_one (c : ℕ) :
    IsLexMinimalExtensionOf (fun _ => c) 1 := by
  simpa using isLexMinimalExtensionOf_of_sum_period (isBinomidIndex_const c)
    (p := 1) (N := 0) Nat.one_pos (by simp [Nat.add_mul])

-- Positive test: at prefix length 0, the atom set is finite and empty, and the closure is FG.
example :
    (AddSubmonoid.closure {η : ℕ → ℕ | IsLexMinimalExtensionOf η 0}).FG ∧
      {η : ℕ → ℕ | IsAtomicBinomidIndex η ∧ IsLexMinimalExtensionOf η 0}.Finite :=
  fg_closure_lexMinimalExtensionsOf 0

-- Positive test: constant 1 belongs to the finite atomic set at prefix length 1.
example : (fun _ : ℕ => 1) ∈
    {η : ℕ → ℕ | IsAtomicBinomidIndex η ∧ IsLexMinimalExtensionOf η 1} ∧
    {η : ℕ → ℕ | IsAtomicBinomidIndex η ∧ IsLexMinimalExtensionOf η 1}.Finite :=
  ⟨⟨isAtomicBinomidIndex_one, const_isLexMinimalExtensionOf_one 1⟩,
    (fg_closure_lexMinimalExtensionsOf 1).2⟩

-- Positive test: every defining relation of the finite presentation lies in the kernel of `f`.
example (k : ℕ) :
    ∃ (n : ℕ) (f : (Fin n → ℕ) →+
        AddSubmonoid.closure {η : ℕ → ℕ | IsLexMinimalExtensionOf η k})
      (R : Set ((Fin n → ℕ) × (Fin n → ℕ))),
      Function.Surjective f ∧ R.Finite ∧ ∀ x y, (x, y) ∈ R → f x = f y := by
  obtain ⟨n, f, hsurj, R, hRfin, hker⟩ :=
    exists_finitePresentation_closure_lexMinimalExtensionsOf k
  refine ⟨n, f, R, hsurj, hRfin, fun x y hxy => ?_⟩
  have hrel : addConGen (fun u v => (u, v) ∈ R) x y := AddCon.le_addConGen x y hxy
  rw [hker] at hrel
  exact (AddCon.ker_rel f).mp hrel

-- Positive test: monotonicity, union characterization, and atomic generation at `k = 1`.
example :
    AddSubmonoid.closure {η : ℕ → ℕ | IsLexMinimalExtensionOf η 0} ≤
      AddSubmonoid.closure {η : ℕ → ℕ | IsLexMinimalExtensionOf η 1} ∧
    (fun _ : ℕ => 1) ∈
      (⋃ k, (AddSubmonoid.closure {η : ℕ → ℕ | IsLexMinimalExtensionOf η k} : Set (ℕ → ℕ))) ∧
    AddSubmonoid.closure {η : ℕ → ℕ | IsAtomicBinomidIndex η ∧ IsLexMinimalExtensionOf η 1} =
      AddSubmonoid.closure {η : ℕ → ℕ | IsLexMinimalExtensionOf η 1} := by
  obtain ⟨hmono, hunion, _, hgen⟩ := iUnion_closure_lexMinimalExtensionsOf
  refine ⟨hmono (Nat.zero_le 1), ?_, hgen 1⟩
  rw [hunion]
  exact ⟨1, const_isLexMinimalExtensionOf_one 1⟩

-- Negative test: `0` is in the closure at length 0, but is not atomic.
example : (0 : ℕ → ℕ) ∈ AddSubmonoid.closure {η : ℕ → ℕ | IsLexMinimalExtensionOf η 0} ∧
    (0 : ℕ → ℕ) ∉ {η : ℕ → ℕ | IsAtomicBinomidIndex η ∧ IsLexMinimalExtensionOf η 0} := by
  refine ⟨AddSubmonoid.zero_mem _, fun h => h.1.2.1 rfl⟩

-- Negative test: constant `2` lies in the span at length 1, yet is not atomic.
example : (fun _ : ℕ => 2) ∈ AddSubmonoid.closure {η : ℕ → ℕ | IsLexMinimalExtensionOf η 1} ∧
    (fun _ : ℕ => 2) ∉ {η : ℕ → ℕ | IsAtomicBinomidIndex η ∧ IsLexMinimalExtensionOf η 1} := by
  have hsum : (fun _ : ℕ => 2) = (fun _ : ℕ => 1) + fun _ : ℕ => 1 := by
    funext _
    rfl
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact add_mem (AddSubmonoid.subset_closure (const_isLexMinimalExtensionOf_one 1))
      (AddSubmonoid.subset_closure (const_isLexMinimalExtensionOf_one 1))
  · rintro ⟨hatom, _⟩
    obtain h | h := hatom.2.2 _ _ (isBinomidIndex_const 1) (isBinomidIndex_const 1) hsum
    · exact Nat.one_ne_zero (congrFun h 0)
    · exact Nat.one_ne_zero (congrFun h 0)

-- Negative test: `(1, 0, 0, ...)` is not a binomid index, so it lies outside the directed union.
example : (fun i : ℕ => if i = 0 then 1 else 0) ∉
    ⋃ k, (AddSubmonoid.closure {η : ℕ → ℕ | IsLexMinimalExtensionOf η k} : Set (ℕ → ℕ)) := by
  rw [iUnion_closure_lexMinimalExtensionsOf.2.1]
  rintro ⟨m, hm⟩
  exact absurd (hm.isBinomidIndex 1 2 (by decide)) (by decide)

end MathlibExtTest.LexMinimalExtensionMonoidGeneration
