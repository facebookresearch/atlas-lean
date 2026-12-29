/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.PairKernel
import Mathlib.Tactic.NormNum

open Matrix MathlibExt.NumberTheory.BoundedTernary

-- The two primes in 36 require different pivots. At 3 the lower left entry of X
-- is not a unit, so the difference of the diagonal entries matters.
example :
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![9, 0; 0, 4]
    let X : Matrix (Fin 2) (Fin 2) ℤ := !![1, 4; 9, -1]
    ∀ q ∈ [4, 9], ∃ r : ZMod q, r ^ 2 = (37 : ℤ) ∧
      ∀ w, (Int.castRingHom (ZMod q)).mapMatrix T *ᵥ w = 0 ↔
        (Int.castRingHom (ZMod q)).mapMatrix X *ᵥ w = r • w := by
  intro T X
  let Y : Matrix (Fin 2) (Fin 2) ℤ := !![0, 4; 0, 0]
  have ht : ∀ p : ℕ, p.Prime → ∃ i j, ¬(p : ℤ) ∣ T i j := by
    intro p hp
    by_cases h : (p : ℤ) ∣ 9
    · refine ⟨1, 1, fun h' => hp.not_dvd_one (Int.natCast_dvd (n := 1) |>.mp ?_)⟩
      change (p : ℤ) ∣ 4 at h'
      exact dvd_sub h (dvd_mul_of_dvd_left h' 2)
    · exact ⟨0, 0, h⟩
  have h := kernel_eq_eigenspace (X := X) (Y := Y) (n := 37)
    (X' := !![1, 9; 4, -1]) (Y' := !![0, 9; 0, 0])
    (by norm_num [T, det_fin_two]) ht (by decide) (by decide) (by decide)
    ⟨1, -4, by decide⟩
  have h36 : T.det.natAbs = 36 := by norm_num [T, det_fin_two]
  have hk := h.2
  rw [h36] at hk
  have hf (p : ℕ) (hp : p.Prime) (h₂ : p ^ 2 ∣ 36) (h₃ : ¬p ^ 3 ∣ 36) :
      Nat.factorization 36 p = 2 := by
    rw [hp.pow_dvd_iff_le_factorization (by decide)] at h₂ h₃
    omega
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · have h₂ := hk 2 (by rw [Nat.mem_primeFactors]; decide)
    rw [hf 2 (by decide) (by decide) (by decide)] at h₂
    exact h₂
  · have h₃ := hk 3 (by rw [Nat.mem_primeFactors]; decide)
    rw [hf 3 (by decide) (by decide) (by decide)] at h₃
    exact h₃

-- The signed determinant can be negative, even when the change of basis has determinant one.
example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![-4, 0; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![-4, 1; 0, 1]
    ∃ G : Matrix (Fin 2) (Fin 2) ℤ, G.det = 1 ∧ G * A = B := by
  intro A B
  have h : B = !![1, 1; 0, 1] * A := by decide
  obtain ⟨G, hG, he, _⟩ := exists_conjugator_of_kernel (A := A) (B := B)
    (by norm_num [A, det_fin_two]) (by norm_num [A, B, det_fin_two]) (by
      intro p _ R w hw
      rw [h, map_mul, ← mulVec_mulVec, hw, mulVec_zero])
  exact ⟨G, hG, he⟩
