/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMullerSelfCorrection

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Tests for the self-correction of Reed–Muller codes

Over $\mathbb F_3$ with one variable, order $d = 1$ and the nodes $S = \{1, 2\}$, the Lagrange
weights at $0$ are $2$ and $-1$, and the decoder returns $2 w(x + v) - w(x + 2v)$. The codeword
$p(y) = y + 1$ corrupted at $y = 0$ is decoded correctly at $x = 1$ along the direction $v = 0$
and wrongly along $v = 1$; at most $2$ directions err, and the decoder succeeds with probability
at least $1 - 2/3$. The restriction of $X_0 + 1$ to the line through $1$ with direction $2$ takes
the value $1$ at $t = 1$ and has degree at most $1$.
-/

@[expose] public section

open Cslib.CodingTheory.ReedMuller Finset MeasureTheory

namespace CSLibExtTest.Coding.ReedMullerSelfCorrection

/-- The nodes `{1, 2}`. -/
private def nodes : Finset (ZMod 3) := {1, 2}

/-- The codeword `y ↦ y + 1`. -/
private def word (y : Fin 1 → ZMod 3) : ZMod 3 := y 0 + 1

/-- The codeword corrupted at the point `0`. -/
private def received (y : Fin 1 → ZMod 3) : ZMod 3 := if y 0 = 0 then 0 else y 0 + 1

/-- The codeword is the table of the degree-one polynomial $X_0 + 1$. -/
private theorem word_mem : word ∈ Cslib.CodingTheory.ReedMuller.code (ZMod 3) (Fin 1) 1 :=
  mem_code_iff.mpr ⟨MvPolynomial.X 0 + MvPolynomial.C 1,
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp)),
    fun y => by simp [word]⟩

/-- The restriction of $X_0 + 1$ to the line through $1$ with direction $2$ takes the value $1$ at
$t = 1$, and has degree at most $1$. -/
example : (lineRestriction (MvPolynomial.X 0 + MvPolynomial.C 1 : MvPolynomial (Fin 1) (ZMod 3))
      ![1] ![2]).eval 1 = 1 ∧
    (lineRestriction (MvPolynomial.X 0 + MvPolynomial.C 1 : MvPolynomial (Fin 1) (ZMod 3))
      ![1] ![2]).natDegree ≤ 1 := by
  refine ⟨?_, (natDegree_lineRestriction_le _ _ _).trans
    ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp)))⟩
  rw [eval_lineRestriction]
  simp only [MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  decide

/-- The Lagrange weights at $0$ of the nodes $1$ and $2$. -/
private theorem weights : lagrangeWeight nodes 1 = 2 ∧ lagrangeWeight nodes 2 = -1 := by
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  refine ⟨?_, ?_⟩
  · rw [lagrangeWeight, nodes, Lagrange.basis_pair_left h12]
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    rw [show (1 - 2 : ZMod 3) = 2 by decide,
      inv_eq_of_mul_eq_one_right (show (2 : ZMod 3) * 2 = 1 by decide)]
    decide
  · rw [lagrangeWeight, nodes, Lagrange.basis_pair_right h12]
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    rw [show (2 - 1 : ZMod 3) = 1 by decide, inv_one, one_mul, zero_sub]

/-- The decoder is $2 w(x + v) - w(x + 2v)$. -/
private theorem decode_eq (w : (Fin 1 → ZMod 3) → ZMod 3) (x v : Fin 1 → ZMod 3) :
    interpolationDecode nodes w x v = 2 * w (x + v) - w (x + (2 : ZMod 3) • v) := by
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  rw [interpolationDecode_eq_sum, show (∑ ν ∈ nodes, lagrangeWeight nodes ν * w (x + ν • v)) =
      lagrangeWeight nodes 1 * w (x + (1 : ZMod 3) • v) +
        lagrangeWeight nodes 2 * w (x + (2 : ZMod 3) • v) from sum_pair h12,
    weights.1, weights.2, one_smul]
  ring

example : interpolationDecode nodes received ![1] ![0] = word ![1] := by
  rw [decode_eq]
  decide

example : interpolationDecode nodes received ![1] ![1] ≠ word ![1] := by
  rw [decode_eq]
  decide

example :
    (univ.filter fun v => interpolationDecode nodes received ![1] v ≠ word ![1]).card ≤ 2 := by
  have hdist : hammingDist received word = 1 := by
    rw [hammingDist]
    decide
  have := card_interpolationDecode_ne_le (S := nodes) (by decide) (by decide) word_mem received ![1]
  rwa [hdist, show nodes.card = 2 from rfl] at this

example :
    letI : MeasurableSpace (Fin 1 → ZMod 3) := ⊤
    1 - (1 + 1) * (1 / 3 : ℝ) ≤ (Measure.uniformOfFinset (univ : Finset (Fin 1 → ZMod 3))).real
      {v | interpolationDecode nodes received ![1] v = word ![1]} := by
  have hdist : hammingDist received word = 1 := by
    rw [hammingDist]
    decide
  obtain ⟨-, h⟩ := self_correction (F := ZMod 3) 1 1
  have := (h nodes (by decide) rfl).2 word word_mem received (1 / 3) (by
    rw [hdist, ZMod.card]
    norm_num) ![1]
  simpa using this

end CSLibExtTest.Coding.ReedMullerSelfCorrection
