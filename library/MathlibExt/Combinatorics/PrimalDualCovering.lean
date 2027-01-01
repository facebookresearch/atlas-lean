/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Mul
import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality

/-!
# Primal–dual approximation for covering linear programs

Both values are infima of real costs. `Combinatorics.CoveringLP.relaxationValue` uses
feasible nonnegative real vectors and `Combinatorics.CoveringLP.optimum` uses feasible
natural-number vectors.

## Main results

`Combinatorics.CoveringLP.primalDual_guarantee` proves the approximation chain
from approximate complementary slackness, weak duality, and the fact that each cost
attained by a feasible natural-number vector is also attained in the relaxation.

## References

V. V. Vazirani, *Approximation Algorithms* (2001), Ch. 15, §15.1.
D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(2011), §7.1, pp. 161–164.
M. X. Goemans and D. P. Williamson,
“A general approximation technique for constrained forest problems”, SIAM Journal on
Computing 24(2) (1995), 296–317, Theorem 2.4.
-/

@[expose] public section

namespace Combinatorics.CoveringLP

open scoped Matrix

/-- **Value of a covering linear program.** For $A\in\mathbb R^{m\times n}$, $b\in\mathbb R^m$ and
$c\in\mathbb R^n$, the infimum $\inf\{c^\top z : z\in\mathbb R^n,\ z\ge0,\ Az\ge b\}$, taken to be
$0$ when this set of values is empty or unbounded below.

Source: V. V. Vazirani, *Approximation Algorithms* (2001), Ch. 15, §15.1. -/
noncomputable def relaxationValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ z : Fin n → ℝ,
    (∀ j, 0 ≤ z j) ∧ (∀ i, b i ≤ (A.mulVec z) i) ∧ v = c ⬝ᵥ z}

/-- **Value of a covering integer program.** For $A\in\mathbb R^{m\times n}$, $b\in\mathbb R^m$ and
$c\in\mathbb R^n$, the infimum $\inf\{c^\top z : z\in\mathbb Z^n_{\ge0},\ Az\ge b\}$, taken to be
$0$ when this set of values is empty or unbounded below.

Source: V. V. Vazirani, *Approximation Algorithms* (2001), Ch. 15, §15.1. -/
noncomputable def optimum {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ z : Fin n → ℕ,
    (∀ i, b i ≤ (A.mulVec (fun j => (z j : ℝ))) i) ∧
      v = c ⬝ᵥ (fun j => (z j : ℝ))}

/-- **Primal–dual approximation schema for covering linear programs.** Let
`A : Matrix (Fin m) (Fin n) ℝ`, `b : Fin m → ℝ`, and `c : Fin n → ℝ` satisfy
`0 ≤ A i j`, `0 ≤ b i`, and `0 ≤ c j` for every `i` and `j`. Let `α β : ℝ` satisfy
`1 ≤ α` and `1 ≤ β`, and let `x : Fin n → ℕ` satisfy `A x ≥ b`, with `x` cast
entrywise to `ℝ`. Let `y : Fin m → ℝ` satisfy `y ≥ 0` and `Aᵀ y ≤ c`.
Assume `α`-approximate primal complementary slackness:
`c j / α ≤ (Aᵀ y) j ≤ c j` whenever `0 < x j`, and `β`-approximate dual
complementary slackness: `b i ≤ (A x) i ≤ β * b i` whenever `0 < y i`.
Then `cᵀx ≤ αβ bᵀy ≤ αβ OPT_LP ≤ αβ OPT_IP`.

The dimensions may be zero. The optimal values are the infima of the real costs attained
by feasible nonnegative real and natural vectors, respectively. These sets of costs are
nonempty because of `x` and bounded below by zero because the costs are nonnegative.

Sources: V. V. Vazirani, *Approximation Algorithms* (2001), Ch. 15, §15.1, for the
statement; D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(2011), §7.1, pp. 161–164, for the set-cover case; M. X. Goemans and D. P. Williamson,
“A general approximation technique for constrained forest problems”, SIAM Journal on
Computing 24(2) (1995), 296–317, Theorem 2.4, for the constrained-forest instance of the
chain. -/
public theorem primalDual_guarantee {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j)
    (α β : ℝ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (x : Fin n → ℕ) (y : Fin m → ℝ)
    (hAx : ∀ i, b i ≤ (A.mulVec (fun j => (x j : ℝ))) i)
    (hy : ∀ i, 0 ≤ y i) (hAty : ∀ j, (Aᵀ.mulVec y) j ≤ c j)
    (hprimalCS : ∀ j, 0 < x j →
      c j / α ≤ (Aᵀ.mulVec y) j ∧ (Aᵀ.mulVec y) j ≤ c j)
    (hdualCS : ∀ i, 0 < y i →
      b i ≤ (A.mulVec (fun j => (x j : ℝ))) i ∧
        (A.mulVec (fun j => (x j : ℝ))) i ≤ β * b i) :
    c ⬝ᵥ (fun j => (x j : ℝ)) ≤ (α * β) * (b ⬝ᵥ y) ∧
    (α * β) * (b ⬝ᵥ y) ≤ (α * β) * relaxationValue A b c ∧
    (α * β) * relaxationValue A b c ≤ (α * β) * optimum A b c
    := by
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hαnonneg : 0 ≤ α := hαpos.le
  have hfactor : 0 ≤ α * β := mul_nonneg hαnonneg (le_trans zero_le_one hβ)
  have hcost : c ⬝ᵥ (fun j => (x j : ℝ)) ≤
      α * ((Aᵀ.mulVec y) ⬝ᵥ (fun j => (x j : ℝ))) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : 0 < x j
    · have h := (div_le_iff₀ hαpos).mp (hprimalCS j hj).1
      have hn : 0 ≤ (Aᵀ.mulVec y) j := by
        change 0 ≤ ∑ i, A i j * y i
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hA i j) (hy i)
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul h le_rfl (Nat.cast_nonneg (x j) : (0 : ℝ) ≤ x j)
          (mul_nonneg hn hαnonneg)
    · have hjzero : x j = 0 := Nat.eq_zero_of_not_pos hj
      simp [hjzero]
  have hcover : y ⬝ᵥ (A.mulVec (fun j => (x j : ℝ))) ≤ β * (y ⬝ᵥ b) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : 0 < y i
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul (hdualCS i hi).2 le_rfl (hy i)
          (mul_nonneg (le_trans zero_le_one hβ) (hb i))
    · have hizero : y i = 0 := le_antisymm (le_of_not_gt hi) (hy i)
      simp [hizero]
  have hreal : Set.Nonempty {v : ℝ | ∃ z : Fin n → ℝ,
      (∀ j, 0 ≤ z j) ∧ (∀ i, b i ≤ (A.mulVec z) i) ∧ v = c ⬝ᵥ z} :=
    ⟨c ⬝ᵥ (fun j => (x j : ℝ)), fun j => (x j : ℝ),
      fun j => Nat.cast_nonneg (x j), hAx, rfl⟩
  have hint : Set.Nonempty {v : ℝ | ∃ z : Fin n → ℕ,
      (∀ i, b i ≤ (A.mulVec (fun j => (z j : ℝ))) i) ∧
        v = c ⬝ᵥ (fun j => (z j : ℝ))} :=
    ⟨c ⬝ᵥ (fun j => (x j : ℝ)), x, hAx, rfl⟩
  have hbounded : BddBelow {v : ℝ | ∃ z : Fin n → ℝ,
      (∀ j, 0 ≤ z j) ∧ (∀ i, b i ≤ (A.mulVec z) i) ∧ v = c ⬝ᵥ z} := by
    refine ⟨0, ?_⟩
    rintro v ⟨z, hz, _, rfl⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (hz j)
  have hdual : b ⬝ᵥ y ≤ relaxationValue A b c := by
    apply le_csInf hreal
    rintro v ⟨z, hz, hAz, rfl⟩
    exact MathlibExt.Analysis.Convex.LPWeakDuality.weak_linear_programming_duality
      Aᵀ c b hy hAty hz (by simpa only [Matrix.transpose_transpose] using hAz)
  have hrelax : relaxationValue A b c ≤ optimum A b c := by
    apply le_csInf hint
    rintro v ⟨z, hAz, rfl⟩
    exact csInf_le hbounded ⟨fun j => (z j : ℝ),
      fun j => Nat.cast_nonneg (z j), hAz, rfl⟩
  refine ⟨?_, mul_le_mul_of_nonneg_left hdual hfactor,
    mul_le_mul_of_nonneg_left hrelax hfactor⟩
  calc
    c ⬝ᵥ (fun j => (x j : ℝ)) ≤
        α * ((Aᵀ.mulVec y) ⬝ᵥ (fun j => (x j : ℝ))) := hcost
    _ = α * (y ⬝ᵥ (A.mulVec (fun j => (x j : ℝ)))) := by
      rw [dotProduct_comm (Aᵀ.mulVec y), Matrix.dotProduct_transpose_mulVec]
    _ ≤ α * (β * (y ⬝ᵥ b)) := mul_le_mul_of_nonneg_left hcover hαnonneg
    _ = (α * β) * (b ⬝ᵥ y) := by rw [dotProduct_comm y b, mul_assoc]

end Combinatorics.CoveringLP
