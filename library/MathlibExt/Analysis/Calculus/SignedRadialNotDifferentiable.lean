/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`benchmark/level1/ma_proofbench_l1_06.lean` in openbmb/ma-proofbench at
commit 31bab4c78fd1b0c464e767d62e9202163d1e9029 (theorem statement and informal description).
Authors: L. Pu et al. (MA-ProofBench)
Licensed under the MIT License.

Copyright (c) 2026 OpenBMB

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The signed radial function at the origin

On the open upper half-plane the function is the Euclidean norm. Comparing the one-sided
derivatives at zero along the rays through $(1,1)$, $(-1,1)$ and $(0,1)$ contradicts the
linearity of a derivative, so the values on the horizontal axis and in the lower half-plane
are never used.
-/

public section

namespace MathlibExt.Analysis.Calculus.SignedRadialNotDifferentiableWanted

/-- **The signed radial function is not differentiable at the origin.** Let
$f : \mathbb{R}^2 \to \mathbb{R}$ be any function with $f(x,y)=\sqrt{x^{2}+y^{2}}$ whenever
$y>0$, with no condition on its values where $y\le0$. Then $f$ is not differentiable at $(0, 0)$.

The source's signed radial function

$$
f(x,y)=
\begin{cases}
\sqrt{x^{2}+y^{2}}, & y>0,\\
x, & y=0,\\
-\sqrt{x^{2}+y^{2}}, & y<0
\end{cases}
$$

is a special case.

Source: MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level I (Real functions; Functions of
several variables), `benchmark/level1/ma_proofbench_l1_06.lean` at
openbmb/ma-proofbench@31bab4c, states the special case of the signed radial function above. The
statement for an arbitrary function agreeing with the norm on the upper half-plane is derived
here.
-/
theorem not_differentiableAt_signed_norm_zero
    {f : ℝ × ℝ → ℝ} (hpos : ∀ x y : ℝ, y > 0 → f (x, y) = Real.sqrt (x ^ 2 + y ^ 2)) :
    ¬ DifferentiableAt ℝ f (0, 0) := by
  rintro ⟨L, hL⟩
  have hrad (c d t : ℝ) (ht : 0 < t) (hd : 0 < d) :
      f ((0, 0) + t • (c, d)) = t * Real.sqrt (c ^ 2 + d ^ 2) := by
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, zero_add]
    rw [hpos _ _ (mul_pos ht hd),
      show (t * c) ^ 2 + (t * d) ^ 2 = t ^ 2 * (c ^ 2 + d ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  -- Along rays into the upper half-plane, the difference of two line derivatives is computed
  -- from one-sided difference quotients on `[0, ∞)`, where `f` is known.
  have key (a b a' b' : ℝ) (hb : 0 < b) (hb' : 0 < b') :
      L (a, b) - L (a', b') = Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (a' ^ 2 + b' ^ 2) := by
    have h1 : HasDerivAt (fun t : ℝ => f ((0, 0) + t • (a, b))) (L (a, b)) 0 :=
      hL.hasLineDerivAt (a, b)
    have h2 : HasDerivAt (fun t : ℝ => f ((0, 0) + t • (a', b'))) (L (a', b')) 0 :=
      hL.hasLineDerivAt (a', b')
    have hc : HasDerivWithinAt
        (fun t : ℝ => t * (Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (a' ^ 2 + b' ^ 2)))
        (Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (a' ^ 2 + b' ^ 2)) (Set.Ici 0) 0 :=
      (hasDerivAt_mul_const _).hasDerivWithinAt
    have heq : Set.EqOn (fun t : ℝ => f ((0, 0) + t • (a, b)) - f ((0, 0) + t • (a', b')))
        (fun t => t * (Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (a' ^ 2 + b' ^ 2))) (Set.Ici 0) := by
      intro t ht
      rcases (Set.mem_Ici.mp ht).eq_or_lt with rfl | ht
      · simp
      · simp only [hrad a b t ht hb, hrad a' b' t ht hb']; ring
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 (Set.mem_Ici.2 le_rfl)).eq_deriv _
      (h1.sub h2).hasDerivWithinAt (hc.congr heq (by simp))
  have k1 := key 1 1 (-1) 1 one_pos one_pos
  have k2 := key 1 1 0 1 one_pos one_pos
  have e1 : L (1, 1) = L (1, 0) + L (0, 1) := by rw [← map_add]; simp
  have e2 : L (-1, 1) = -L (1, 0) + L (0, 1) := by rw [← map_neg, ← map_add]; simp
  have hs : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num at k1 k2
  linarith

end MathlibExt.Analysis.Calculus.SignedRadialNotDifferentiableWanted
