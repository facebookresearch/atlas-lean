/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`benchmark/level1/ma_proofbench_l1_44.lean` (openbmb/ma-proofbench, commit
31bab4c78fd1b0c464e767d62e9202163d1e9029): the statement of Cauchy's formula.
Authors: Lushi Pu, Weiming Zhang, Xinheng Xie, Zixuan Fu, Bingxiang He, Hongya Lyu, Xin Li,
Jie Zhou and Yudong Wang (MA-ProofBench)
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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cauchy's formula for the twice-iterated integral

Swap the order of integration (Fubini) over the triangle `{(t, τ) | α < τ ≤ t ≤ s}`: the inner
integral over `t ∈ [τ, s]` of the constant `f τ` is `(s - τ) • f τ`.
-/

open Set MeasureTheory intervalIntegral

namespace MathlibExt.Analysis.Calculus.IteratedIntegralCauchyFormulaWanted

/-- **Cauchy's formula for the twice-iterated integral.** Let $E$ be a real normed space, let
$\alpha, \beta$ be real numbers and let $f : \mathbb{R} \to E$ be interval integrable on
$[\alpha, \beta]$. Then for every $s \in [\alpha, \beta]$,

$$\int_\alpha^s \Bigl(\int_\alpha^t f(\tau)\,d\tau\Bigr)\,dt = \int_\alpha^s (s - t)\, f(t)\,dt.$$

The source's setting, with $E$ a Banach space, $\alpha \le \beta$ and $f$ continuous on
$[\alpha, \beta]$, is a special case. Completeness of $E$ is not needed (without it every Bochner
integral is $0$), and $\alpha \le \beta$ is implied by the existence of $s \in [\alpha, \beta]$.

Source: MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level I (Real functions; Functions of
one variable), `benchmark/level1/ma_proofbench_l1_44.lean` at openbmb/ma-proofbench@31bab4c.
-/
public theorem intervalIntegral_intervalIntegral_eq_integral_sub_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : ℝ} (f : ℝ → E) (hf : IntervalIntegrable f volume α β) :
    ∀ s ∈ Set.Icc α β,
      (∫ t in α..s, (∫ τ in α..t, f τ))
        = (∫ t in α..s, (s - t) • f t) := by
  intro s hs
  by_cases hE : CompleteSpace E
  swap
  · simp [intervalIntegral, integral_of_not_completeSpace hE]
  have hfs : IntegrableOn f (Ioc α s) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.1.trans hs.2)).mp hf).mono_set
      (Ioc_subset_Ioc_right hs.2)
  rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
  set μ := volume.restrict (Ioc α s) with hμ
  let F : ℝ → ℝ → E := fun t τ => if τ ≤ t then f τ else 0
  have hFi : Function.uncurry F = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => f p.2) := by
    funext p
    simp only [Function.uncurry, F, Set.indicator, mem_ofPred_eq]
  have hg : Integrable (fun p : ℝ × ℝ => f p.2) (μ.prod μ) := hfs.comp_snd μ
  have hF : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [hFi]
    exact hg.indicator (measurableSet_le measurable_snd measurable_fst)
  calc
    (∫ t in Ioc α s, ∫ τ in α..t, f τ) = ∫ t, ∫ τ, F t τ ∂μ ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      rw [intervalIntegral.integral_of_le ht.1.le]
      have h1 : (fun τ => F t τ) = (Iic t).indicator f := by
        funext τ
        simp only [F, Set.indicator, mem_Iic]
      change _ = ∫ τ in Ioc α s, F t τ
      rw [h1, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right ht.2]
    _ = ∫ τ, ∫ t, F t τ ∂μ ∂μ := integral_integral_swap hF
    _ = ∫ τ in Ioc α s, (s - τ) • f τ := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun τ hτ => ?_)
      have h1 : (fun t => F t τ) = (Ici τ).indicator (fun _ => f τ) := by
        funext t
        simp only [F, Set.indicator, mem_Ici]
      have h2 : Ioc α s ∩ Ici τ = Icc τ s := by
        ext t
        simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩
          exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨hτ.1.trans_le h1, h2⟩, h1⟩
      change ∫ t in Ioc α s, F t τ = _
      rw [h1, setIntegral_indicator measurableSet_Ici, h2, setIntegral_const]
      simp [Measure.real, Real.volume_Icc, sub_nonneg.mpr hτ.2]

end MathlibExt.Analysis.Calculus.IteratedIntegralCauchyFormulaWanted
