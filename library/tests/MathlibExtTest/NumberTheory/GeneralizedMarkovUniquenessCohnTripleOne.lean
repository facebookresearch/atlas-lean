/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessCohnTripleOne

open MetaMathlibExt

-- For k = 1 and ℓ = -1, compute with the explicit matrices from Proposition 3.4.
private abbrev p : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; -7, 6]
private abbrev q : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 3, 4]
private abbrev r : Matrix (Fin 2) (Fin 2) ℤ := !![3, 1; 5, 2]
private abbrev s : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 6, 1]

-- Test-only bridges: the public API has no evaluation rules for these root and predicate data.
private theorem root_values :
    genCohnP1 1 (-1) = p ∧ genCohnQ1 1 (-1) = q ∧ genCohnR1 1 (-1) = r ∧ genCohnS 1 = s := by
  unfold genCohnP1 genCohnQ1 genCohnR1 genCohnS
  decide

private theorem cohn_one_conditions {P Q R : Matrix (Fin 2) (Fin 2) ℤ} :
    IsGenCohnTriple 1 P Q R 1 1 1 ↔
      P 0 1 = 1 ∧ Q 0 1 = 1 ∧ R 0 1 = 1 ∧ Q = P * R - genCohnS 1 ∧
        (P.det = 1 ∧ P.trace = 5) ∧ (Q.det = 1 ∧ Q.trace = 5) ∧ (R.det = 1 ∧ R.trace = 5) := by
  have hOne := isGenMarkovTriple_one_one_one 1
  have hNumber : IsGenMarkovNumber 1 1 := by
    unfold IsGenMarkovNumber
    exact ⟨1, 1, hOne⟩
  have hMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) (hEntry : M 0 1 = 1) :
      IsGenCohnMatrix 1 M ↔ M.det = 1 ∧ M.trace = 5 := by
    unfold IsGenCohnMatrix
    constructor
    · rintro ⟨hd, n, hn, -, ht⟩
      have hn' : n = 1 := by exact_mod_cast hn.symm.trans hEntry
      subst n
      exact ⟨hd, ht⟩
    · rintro ⟨hd, ht⟩
      exact ⟨hd, 1, hEntry, hNumber, ht⟩
  unfold IsGenCohnTriple
  simp only [Nat.cast_one]
  constructor
  · rintro ⟨hP, hQ, hR, hProd, hp, hq, hr, -⟩
    exact ⟨hp, hq, hr, hProd, (hMatrix P hp).1 hP, (hMatrix Q hq).1 hQ, (hMatrix R hr).1 hR⟩
  · rintro ⟨hp, hq, hr, hProd, hP, hQ, hR⟩
    exact ⟨(hMatrix P hp).2 hP, (hMatrix Q hq).2 hQ, (hMatrix R hr).2 hR, hProd, hp, hq, hr, hOne⟩

-- Compute the entries, determinants, traces and product of the exported root matrices.
example : IsGenCohnTriple 1 (genCohnP1 1 (-1)) (genCohnQ1 1 (-1)) (genCohnR1 1 (-1)) 1 1 1 := by
  obtain ⟨hp, hq, hr, hs⟩ := root_values
  rw [hp, hq, hr, cohn_one_conditions, hs]
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
    norm_num [Matrix.det_fin_two, Matrix.trace_fin_two]

-- Independently recover the other matrices when the first matrix is fixed to p.
private theorem recover (Q R : Matrix (Fin 2) (Fin 2) ℤ) (hQ : Q = p * R - s)
    (hq : Q 0 1 = 1) (hr : R 0 1 = 1) (ht : R.trace = 5) (hd : R.det = 1) :
    Q = q ∧ R = r := by
  have h11 : R 1 1 = 2 := by
    rw [hQ] at hq
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at hq
    change -1 * R 0 1 + 1 * R 1 1 - 0 = 1 at hq
    omega
  have h00 : R 0 0 = 3 := by
    rw [Matrix.trace_fin_two, h11] at ht
    omega
  have h10 : R 1 0 = 5 := by
    rw [Matrix.det_fin_two, h00, h11, hr] at hd
    omega
  have hR : R = r := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact hr
    · exact h10
    · exact h11
  refine ⟨?_, hR⟩
  rw [hQ, hR]
  decide

example (Q R : Matrix (Fin 2) (Fin 2) ℤ)
    (h : IsGenCohnTriple 1 (genCohnP1 1 (-1)) Q R 1 1 1) :
    Q = genCohnQ1 1 (-1) ∧ R = genCohnR1 1 (-1) := by
  obtain ⟨hp, hq, hr, hs⟩ := root_values
  rw [hp, cohn_one_conditions, hs] at h
  rw [hq, hr]
  obtain ⟨_, hQ, hR, hProd, _, _, hd, ht⟩ := h
  exact recover Q R hProd hQ hR ht hd

example (h : IsGenCohnTriple 1 p q r 1 1 1) :
    ∃ ℓ, p = genCohnP1 1 ℓ ∧ q = genCohnQ1 1 ℓ ∧ r = genCohnR1 1 ℓ :=
  (isGenCohnTriple_one_iff 1).2 _ _ _ h

end MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessCohnTripleOne
