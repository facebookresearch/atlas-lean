/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.ReducedGaleDiagram

@[expose] public section

open Matrix MathlibExt.RingTheory.ReducedGaleDiagram

namespace MathlibExtTest.RingTheory.ReducedGaleDiagram

/-- The `1 × 3` matrix `(1 1 1)`, of rank `1 = 3 - 2`. -/
abbrev A₃ : Matrix (Fin (3 - 2)) (Fin 3) ℤ := fun _ _ => 1

/-- The matrix with columns `(1, 0, -1)` and `(0, 1, -1)`, a basis of the integer kernel of `A₃`. -/
abbrev B₃ : Matrix (Fin 3) (Fin 2) ℤ := !![1, 0; 0, 1; -1, -1]

/-- Non-vacuity: every integer vector `z` with `A₃ z = 0` is `B₃ c` for exactly one `c ∈ ℤ²`. -/
theorem B₃_unique : ∀ z : Fin 3 → ℤ, A₃ *ᵥ z = 0 → ∃! c : Fin 2 → ℤ, z = B₃ *ᵥ c := by
  intro z hz
  have h : z 0 + z 1 + z 2 = 0 := by
    simpa [A₃, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hz 0
  refine ⟨![z 0, z 1], ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [B₃, mulVec, dotProduct, Fin.sum_univ_two]
    omega
  · intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [B₃, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i
    fin_cases i <;> simp [h0, h1]

/-- The rows `(1, 0)`, `(0, 1)` and `(-1, -1)` of `B₃` are nonzero. -/
theorem B₃_row_ne_zero : ∀ i, B₃ i ≠ 0 := by
  intro i h
  fin_cases i
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 0

/-- The reduced Gale diagram of `A₃` for `B₃` is `(0, 1)`, `(-1, 0)`, `(1, -1)`. -/
example (hA : (A₃.map (Int.cast : ℤ → ℚ)).rank = 3 - 2) :
    reducedGaleDiagram (by norm_num) A₃ hA B₃ B₃_unique B₃_row_ne_zero =
      !![0, 1; -1, 0; 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- A row `(2, 4)` reduces to `(-2, 1)`: the turned row `(-4, 2)` divided by `gcd(2, 4) = 2`. -/
example (A : Matrix (Fin (3 - 2)) (Fin 3) ℤ) (hA : (A.map (Int.cast : ℤ → ℚ)).rank = 3 - 2)
    (B : Matrix (Fin 3) (Fin 2) ℤ) (hB : ∀ z : Fin 3 → ℤ, A *ᵥ z = 0 → ∃! c : Fin 2 → ℤ, z = B *ᵥ c)
    (hrow : ∀ i, B i ≠ 0)
    (h0 : B 0 0 = 2) (h1 : B 0 1 = 4) :
    reducedGaleDiagram (by norm_num) A hA B hB hrow 0 = ![-2, 1] := by
  ext j
  fin_cases j <;> simp [h0, h1] <;> decide

end MathlibExtTest.RingTheory.ReducedGaleDiagram
