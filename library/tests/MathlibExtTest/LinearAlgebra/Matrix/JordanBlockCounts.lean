/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.JordanBlockCounts
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for recovering Jordan block sizes from nullities -/

open Module LinearMap Finset

-- The eigenvalue 2 has chains of lengths 3 and 1; the eigenvalue 5 has one of length 2.
private abbrev d : Fin 3 → ℕ := ![2, 0, 1]
private abbrev μ : Fin 3 → ℚ := ![2, 2, 5]
private abbrev Idx := Σ i, Fin (d i + 1)
private abbrev V := Idx → ℚ
private noncomputable abbrev b := Pi.basisFun ℚ Idx
private noncomputable def T : Module.End ℚ V :=
  b.constr ℚ fun x ↦ Fin.cases (μ x.1 • b ⟨x.1, 0⟩)
    (fun j ↦ μ x.1 • b ⟨x.1, j.succ⟩ + b ⟨x.1, j.castSucc⟩) x.2

private lemma h0 (i) : T (b ⟨i, 0⟩) = μ i • b ⟨i, 0⟩ := by simp [T]

private lemma hs (i) (j : Fin (d i)) :
    T (b ⟨i, j.succ⟩) = μ i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩ := by simp [T]

private noncomputable abbrev nullity (a : ℚ) (k : ℕ) :=
  finrank ℚ (ker ((T - algebraMap ℚ (Module.End ℚ V) a) ^ k))

example : nullity 2 1 = 2 ∧ nullity 2 2 = 3 ∧ nullity 2 3 = 4 ∧ nullity 2 4 = 4 := by
  have h (k) := (T.jordanBlockCounts_of_chainBasis d μ b h0 hs 2 k).1
  have hv (k m : ℕ) (hm : (∑ i, if μ i = 2 then min k (d i + 1) else 0) = m) :
      nullity 2 k = m := (h k).trans hm
  exact ⟨hv 1 2 (by decide), hv 2 3 (by decide), hv 3 4 (by decide), hv 4 4 (by decide)⟩

-- The length-two block belongs to 5, not 2. The exact-size formula distinguishes them.
example : 2 * nullity 2 2 = nullity 2 1 + nullity 2 3 ∧
    2 * nullity 5 2 = nullity 5 1 + nullity 5 3 + 1 := by
  have h (a : ℚ) := (T.jordanBlockCounts_of_chainBasis d μ b h0 hs a 1).2.2
  have h₂ : (univ.filter fun i ↦ μ i = 2 ∧ d i = 1).card = 0 := by decide
  have h₅ : (univ.filter fun i ↦ μ i = 5 ∧ d i = 1).card = 1 := by decide
  exact ⟨by simpa only [h₂, Nat.add_zero] using h 2, by simpa only [h₅] using h 5⟩

-- No assumption that the shift is an eigenvalue: all these nullities vanish.
example (k : ℕ) : nullity 7 k = 0 := by
  simpa [d, μ, Fin.sum_univ_three] using (T.jordanBlockCounts_of_chainBasis d μ b h0 hs 7 k).1
