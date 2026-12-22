/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Weighted norms on a diagonal quadratic cone

## References
* P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210313121153id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf),
  Proposition 16.8, p. 122.
-/

namespace MetaMathlibExt
open Finset Real

/-- **Two weighted norms are proportional on a diagonal Legendre cone.**
Let the positive integer weights $a_i$ be squarefree and pairwise coprime. Let $x$ be a
real vector and let $j$ be the coordinate carrying the minus sign, so that the sum of
$a_i x_i^2$ for $i\ne j$ equals $a_j x_j^2$. The weighted Euclidean norm of $x$ equals
$\sqrt{2\prod_i a_i}$ times the largest of the ratios $|x_i|/\sqrt{\prod_{k\ne i}a_k}$.
The squarefree and pairwise-coprime hypotheses follow the source; the proof does not use them.

Source: P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210313121153id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf),
Proposition 16.8, p. 122, attributed there to L. M. Nunley. -/
public theorem legendre_cone_weighted_norm_identity {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha : ∀ i, 0 < a i) (_hs : ∀ i, Squarefree (a i))
    (_hc : Pairwise (fun i j ↦ (a i).Coprime (a j)))
    (x : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (hx : ∑ i ∈ univ.erase j, (a i : ℝ) * x i ^ 2 = (a j : ℝ) * x j ^ 2) :
    √(∑ i, (a i : ℝ) * x i ^ 2) = √(2 * ∏ i, (a i : ℝ)) *
      univ.sup' univ_nonempty (fun i ↦ |x i| / √(∏ k ∈ univ.erase i, (a k : ℝ))) := by
  classical
  let t i := (a i : ℝ) * x i ^ 2
  let b i := ∏ k ∈ univ.erase i, (a k : ℝ)
  let P := ∏ i, (a i : ℝ)
  let u i := |x i| / √(b i)
  have pos (i) : 0 < (a i : ℝ) := by exact_mod_cast ha i
  have pb (i) : 0 < b i := Finset.prod_pos (fun k _ ↦ pos k)
  have pp : 0 < P := Finset.prod_pos (fun k _ ↦ pos k)
  have nn (i) : 0 ≤ t i := mul_nonneg (pos i).le (sq_nonneg _)
  have scale (i) : √P * u i = √(t i) := by
    have ep : P = (a i : ℝ) * b i := (univ.mul_prod_erase (fun k ↦ (a k : ℝ)) (mem_univ i)).symm
    dsimp only [u, t]; rw [ep, sqrt_mul (pos i).le, sqrt_mul (pos i).le, sqrt_sq_eq_abs]
    field_simp [(sqrt_pos.mpr (pb i)).ne']
  have mm : univ.sup' univ_nonempty u = u j := by
    refine le_antisymm ((sup'_le_iff ..).mpr ?_) (le_sup' u (mem_univ j))
    intro i _; by_cases he : i = j
    · simp [he]
    · apply (mul_le_mul_iff_right₀ (sqrt_pos.mpr pp)).mp
      rw [scale, scale]; apply sqrt_le_sqrt
      exact (single_le_sum (f := t) (fun k _ ↦ nn k) (mem_erase.mpr ⟨he,mem_univ i⟩)).trans hx.le
  have total : ∑ i, t i = 2 * t j := by
    rw [← univ.sum_erase_add t (mem_univ j)]; change (∑ i ∈ univ.erase j, t i) + t j = _
    change (∑ i ∈ univ.erase j, t i) = t j at hx; rw [hx, two_mul]
  change √(∑ i, t i) = √(2 * P) * univ.sup' univ_nonempty u
  rw [total, mm, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_assoc, scale]

end MetaMathlibExt
