/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Parallel sum of two finite zero-sum games -/

@[expose] public section

namespace MathlibExt.GameTheory.ZeroSumLP

open Matrix Convexity Finset

variable {m n k l : ℕ}

/-- **Parallel sum of matrix games.** Both players choose a component and a pure action in it.
When the choices of component agree the row player receives that game's matrix entry; when they
differ the payoff is zero. The column player's payoff is the negative of the row player's.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors’ version of
December 13, 2016, Definition 3.1.2. -/
def parallelSum (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin k) (Fin l) ℝ) :
    Matrix (Fin (m + k)) (Fin (n + l)) ℝ :=
  Matrix.of (Fin.append (fun i => Fin.append (A i) 0) (fun i => Fin.append 0 (B i)))

private noncomputable def mix (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin k))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) : StdSimplex ℝ (Fin (m + k)) :=
  StdSimplex.ofWeights (Fin.append (fun i => a * p.weights i) (fun i => b * q.weights i))
    (Fin.addCases (fun i => by simpa using mul_nonneg ha (p.weights_nonneg i))
      (fun i => by simpa using mul_nonneg hb (q.weights_nonneg i))) (by
      rw [Fin.sum_univ_add]
      simpa only [Fin.append_left, Fin.append_right, ← mul_sum, StdSimplex.total_of_fintype,
        mul_one] using hs)

private theorem guarantees (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :
    ∃ (p : StdSimplex ℝ (Fin (m + 1))) (q : StdSimplex ℝ (Fin (n + 1))),
      (∀ j, matrixGameValue A ≤ (p.weights ᵥ* A) j) ∧
      ∀ i, (A *ᵥ q.weights) i ≤ matrixGameValue A := by
  obtain ⟨x, y, hx, hy, vx, vy⟩ := exists_isRowLPOptimal_isColLPOptimal (by omega) (by omega) A
  obtain ⟨p, _, hp⟩ := hx.1.exists_stdSimplex
  obtain ⟨q, _, hq⟩ := hy.1.exists_stdSimplex
  exact ⟨p, q, vx ▸ hp, vy ▸ hq⟩

/-- **Value of a parallel sum.** Let two finite zero-sum matrix games with nonempty action sets
have positive values $v_1$ and $v_2$. The row player's value in their parallel sum, with mismatched
component choices worth zero, is $v_1v_2/(v_1+v_2)$.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors’ version of
December 13, 2016, §3.1, computation following Definition 3.1.2. -/
theorem matrixGameValue_parallelSum (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (B : Matrix (Fin (k + 1)) (Fin (l + 1)) ℝ) (hA : 0 < matrixGameValue A)
    (hB : 0 < matrixGameValue B) :
    matrixGameValue (parallelSum A B) =
      matrixGameValue A * matrixGameValue B / (matrixGameValue A + matrixGameValue B) := by
  obtain ⟨p, q, hp, hq⟩ := guarantees A
  obtain ⟨r, s, hr, hs⟩ := guarantees B
  let v := matrixGameValue A
  let w := matrixGameValue B
  let a := w / (v + w)
  let b := v / (v + w)
  have hd : 0 < v + w := add_pos hA hB
  have ha : 0 ≤ a := div_nonneg hB.le hd.le
  have hb : 0 ≤ b := div_nonneg hA.le hd.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
  have av : a * v = v * w / (v + w) := by dsimp [a]; ring
  have bw : b * w = v * w / (v + w) := by dsimp [b]; ring
  change matrixGameValue (parallelSum A B) = v * w / (v + w)
  apply (matrixGameValue_eq_of_certificate (mix p r a b ha hb hab) (mix q s a b ha hb hab) ?_ ?_).1
  · apply Fin.addCases
    · intro j
      rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_add]
      simpa [parallelSum, mix, Matrix.vecMul_apply_eq_sum, mul_assoc, ← mul_sum, ← av] using
        mul_le_mul_of_nonneg_left (hp j) ha
    · intro j
      rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_add]
      simpa [parallelSum, mix, Matrix.vecMul_apply_eq_sum, mul_assoc, ← mul_sum, ← bw] using
        mul_le_mul_of_nonneg_left (hr j) hb
  · apply Fin.addCases
    · intro i
      rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add]
      simpa [parallelSum, mix, Matrix.mulVec_apply_eq_sum, mul_left_comm, mul_sum, ← av] using
        mul_le_mul_of_nonneg_left (hq i) ha
    · intro i
      rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add]
      simpa [parallelSum, mix, Matrix.mulVec_apply_eq_sum, mul_left_comm, mul_sum, ← bw] using
        mul_le_mul_of_nonneg_left (hs i) hb

end MathlibExt.GameTheory.ZeroSumLP
