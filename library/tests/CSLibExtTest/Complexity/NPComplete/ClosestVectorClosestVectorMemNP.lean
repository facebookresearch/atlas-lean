/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ClosestVectorClosestVectorMemNP

/-!
# CLOSEST VECTOR PROBLEM verifier tests

The verifier supplied by
`MetaMathlibExt.Complexity.NPComplete.ClosestVector.closestVector_mem_NP`
accepts a negative target near a nonzero lattice point and rejects a target outside the radius,
a singular basis, and a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.ClosestVectorClosestVectorMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ClosestVector

private def lattice (b : ℕ) : ClosestVectorInstance := ([[(5, 0)]], [(0, b)], 1)

private def singular : ClosestVectorInstance :=
  ([[(2, 0), (3, 0)], [(4, 0), (6, 0)]], [(2, 0), (3, 0)], 1)

private theorem lattice_wellFormed (b : ℕ) : WellFormed (lattice b) := by
  let A : Matrix (Fin 1) (Fin 1) ℤ := basisMatrix (lattice b)
  have hdet : A.det = 5 := Matrix.det_fin_one A
  refine ⟨by simp [lattice, dim], ?_, rfl, Nat.zero_lt_one⟩
  change A.det ≠ 0
  rw [hdet]
  decide

private theorem near : closestVectorDec (bitEncode (lattice 9)) = true := by
  have h : ClosestVectorFeasible (lattice 9) := ⟨fun _ => -2, by decide⟩
  simp [closestVectorDec, lattice_wellFormed, h]

private theorem far : closestVectorDec (bitEncode (lattice 8)) = false := by
  have h : ¬ClosestVectorFeasible (lattice 8) := by
    rintro ⟨x, hx⟩
    let c : Fin 1 → ℤ := x
    change ∑ j : Fin 1, ((∑ k : Fin 1, c k * basisMatrix (lattice 8) k j) -
      target (lattice 8) j) ^ 2 ≤ (1 : ℤ) ^ 2 at hx
    simp only [Fin.sum_univ_one] at hx
    change (c 0 * 5 - (-8)) ^ 2 ≤ (1 : ℤ) ^ 2 at hx
    have hdist := sq_le_sq.mp hx
    rw [abs_one, abs_le] at hdist
    omega
  simp [closestVectorDec, h]

private theorem badBasis : closestVectorDec (bitEncode singular) = false := by
  have h : ¬WellFormed singular := by
    intro hw
    let A : Matrix (Fin 2) (Fin 2) ℤ := basisMatrix singular
    exact hw.2.1 (show A.det = 0 from Matrix.det_fin_two A)
  simp [closestVectorDec, h]

private theorem truncated : closestVectorDec [true] = false := rfl

example :
    ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool, Cslib.Complexity.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode (lattice 9)).length ∧
        R (bitEncode (lattice 9), w) = true) ∧
      (∀ w, w.length ≤ p.eval (bitEncode (lattice 8)).length →
        R (bitEncode (lattice 8), w) = false) ∧
      (∀ w, w.length ≤ p.eval (bitEncode singular).length →
        R (bitEncode singular, w) = false) ∧
      (∀ w, w.length ≤ p.eval 1 → R ([true], w) = false) := by
  obtain ⟨p, R, hp, hR⟩ := closestVector_mem_NP
  have reject {b : List Bool} (hb : closestVectorDec b = false)
      (w : List Bool) (hw : w.length ≤ p.eval b.length) : R (b, w) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have h := (hR b).mpr ⟨w, hw, ht⟩
    simp [hb] at h
  exact ⟨p, R, hp, (hR _).mp near, reject far, reject badBasis, reject truncated⟩

end CSLibExtTest.Complexity.NPComplete.ClosestVectorClosestVectorMemNP
