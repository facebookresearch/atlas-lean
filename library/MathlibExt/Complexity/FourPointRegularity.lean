/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeAffinity
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Four-point criterion for small Fourier bias.** For a real test $f$ on the Boolean cube
and $\varepsilon\ge0$, compare its four-point correlation on a random additive parallelogram
with the fourth power of its mean. If every nonconstant parity has correlation magnitude at
most $\varepsilon$, the
excess is at most $\varepsilon^2\operatorname{Var}(f)$. If one exceeds $\varepsilon$, the
excess is at least $\varepsilon^4$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.1, Proposition 6.7, pp. 144–145. -/
theorem four_point_regularity {n : ℕ} (f : BoolCube n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    let reg := ∀ S : Finset (Fin n), S.Nonempty → |boolFourierCoeff n f S| ≤ ε
    let excess := (𝔼 x, 𝔼 y, 𝔼 z, f x * f y * f z * f (cubeMul (cubeMul x y) z)) - (𝔼 x, f x)^4
    (reg → excess ≤ ε^2 * boolVariance f) ∧ (¬ reg → ε^4 ≤ excess) := by
  intro reg excess
  let a := boolFourierCoeff n f
  let A := (univ : Finset (Finset (Fin n))).filter Finset.Nonempty
  have eq : excess = ∑ S ∈ A, a S ^ 4 := by
    dsimp only [excess]; rw [expect_four_mul_eq_sum_boolFourierCoeff_fourth,
      expect_eq_boolFourierCoeff_empty, ← sum_erase_add _ _ (mem_univ ∅),add_sub_cancel_right]
    congr 1
    ext S
    simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true,
      true_and, Finset.ne_empty_iff_nonempty]
  rw [eq]; constructor
  · intro h; rw [boolVariance_eq_sum_sq,mul_sum]
    apply sum_le_sum; intro S hS
    have le := pow_le_pow_left₀ (abs_nonneg _) (h S (mem_filter.mp hS).2) 2
    rw [sq_abs] at le
    nlinarith only [mul_le_mul_of_nonneg_right le (sq_nonneg (a S))]
  · intro bad; change ¬ ∀ S, S.Nonempty → |a S| ≤ ε at bad
    push Not at bad; obtain ⟨S,ne,big⟩ := bad
    have le := pow_le_pow_left₀ hε big.le 4
    rw [show |a S|^4 = a S^4 by rw [show 4 = 2*2 by decide,pow_mul,sq_abs, ← pow_mul]] at le
    exact le.trans (single_le_sum (s := A) (f := fun U => a U ^ 4) (fun U _ => by positivity)
      (mem_filter.mpr ⟨mem_univ _,ne⟩))

end BooleanCube
