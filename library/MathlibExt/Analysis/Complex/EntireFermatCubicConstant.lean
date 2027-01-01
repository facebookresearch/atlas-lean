/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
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

Attribution and modification notice: the statement is adapted from openbmb/ma-proofbench at commit
31bab4c78fd1b0c464e767d62e9202163d1e9029, `benchmark/level2/ma_proofbench_l2_61.lean`
(MA-ProofBench, L. Pu et al., *MA-ProofBench: A Two-Tiered Evaluation of LLMs for Theorem
Proving in Mathematical Analysis*, arXiv:2606.13782; also distributed in the Hugging Face dataset
openbmb/MA-ProofBench), under the MIT license above. The ATLAS import converted the statement to
`theorem_wanted`, named and documented it in the namespace below, and used a public module import.
This file weakens the benchmark's hypothesis that `g` is entire to continuity of `g` (the benchmark
statement is the special case), updates the docstring accordingly, supplies a proof, and narrows the
imports.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Complex.GreatPicard

/-!
# Entire solutions of the Fermat cubic

Dividing by the nowhere-zero sum of the two functions yields an entire function omitting
both roots of a quadratic. Great Picard at infinity and Liouville force this quotient to be
constant. The cubic identity then bounds the original functions. Only one of the two functions
needs to be entire: a continuous cube root of the entire function `1 - f³` is itself entire, by
the removable singularity theorem at the isolated zeros.
-/

open Set Bornology
open MathlibExt.Analysis.Complex.GreatPicardWanted

noncomputable section

namespace MathlibExt.Analysis.Complex.EntireFermatCubicConstantWanted

private theorem exists_two_quadratic_roots :
    ∃ a b : ℂ, a ≠ b ∧ a ^ 3 + (1 - a) ^ 3 = 0 ∧ b ^ 3 + (1 - b) ^ 3 = 0 := by
  let k : ℂ := Complex.I / (Real.sqrt 3 : ℝ)
  have hk : k ^ 2 = -(1 / 3 : ℂ) := by
    dsimp only [k]
    rw [div_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
    norm_num
  have hk0 : k ≠ 0 := by
    intro h
    norm_num [h] at hk
  let a : ℂ := (1 + k) / 2
  let b : ℂ := (1 - k) / 2
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro h
    apply hk0
    dsimp only [a, b] at h
    linear_combination h
  · calc
      _ = (1 + 3 * k ^ 2) / 4 := by dsimp only [a]; ring
      _ = 0 := by rw [hk]; norm_num
  · calc
      _ = (1 + 3 * k ^ 2) / 4 := by dsimp only [b]; ring
      _ = 0 := by rw [hk]; norm_num

open Filter Topology in
/-- A continuous cube root of an entire function is entire. -/
private theorem differentiable_of_pow_three_eq {F g : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hg : Continuous g) (h : ∀ z, g z ^ 3 = F z) : Differentiable ℂ g := by
  have hne : ∀ z₀, g z₀ ≠ 0 → DifferentiableAt ℂ g z₀ := by
    intro z₀ hz₀
    let q : ℂ → ℂ := fun z => g z ^ 2 + g z * g z₀ + g z₀ ^ 2
    have hqc : ContinuousAt q z₀ := by
      have := hg.continuousAt (x := z₀)
      exact ((this.pow 2).add (this.mul continuousAt_const)).add continuousAt_const
    have hq0 : q z₀ ≠ 0 := by
      have : q z₀ = 3 * g z₀ ^ 2 := by simp only [q]; ring
      rw [this]
      exact mul_ne_zero three_ne_zero (pow_ne_zero 2 hz₀)
    have hev : ∀ᶠ z in 𝓝[≠] z₀, q z ≠ 0 :=
      (hqc.eventually_ne hq0).filter_mono nhdsWithin_le_nhds
    have hslope : Tendsto (slope F z₀) (𝓝[≠] z₀) (𝓝 (deriv F z₀)) :=
      hasDerivAt_iff_tendsto_slope.1 (hF z₀).hasDerivAt
    have hqt : Tendsto q (𝓝[≠] z₀) (𝓝 (q z₀)) := hqc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := hslope.div hqt hq0
    refine (hasDerivAt_iff_tendsto_slope.2 (hlim.congr' ?_)).differentiableAt
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hz'
    have hzz : z - z₀ ≠ 0 := sub_ne_zero.2 hz'
    simp only [Pi.div_apply, slope_def_field]
    rw [← h z, ← h z₀, div_div,
      div_eq_div_iff (mul_ne_zero hzz hz) hzz]
    simp only [q]
    ring
  intro z₀
  by_cases hz₀ : g z₀ = 0
  · rcases (hF.analyticAt z₀).eventually_eq_zero_or_eventually_ne_zero with hzero | hnz
    · have hev : g =ᶠ[𝓝 z₀] fun _ => 0 := hzero.mono fun z hz => by
        have h3 := h z
        rw [hz] at h3
        exact (pow_eq_zero_iff (by norm_num)).1 h3
      exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hev
    · obtain ⟨U, hU, hUF⟩ : ∃ U ∈ 𝓝 z₀, ∀ z ∈ U, z ≠ z₀ → F z ≠ 0 := by
        rw [eventually_nhdsWithin_iff] at hnz
        exact ⟨_, hnz, fun z hz hne => hz hne⟩
      have hon : DifferentiableOn ℂ g (U \ {z₀}) := fun z hz =>
        (hne z fun h0 => hUF z hz.1 hz.2 (by rw [← h z, h0]; norm_num)).differentiableWithinAt
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU).1
        ⟨hon, hg.continuousAt⟩).differentiableAt hU
  · exact hne z₀ hz₀

/-- **Entire solutions of the Fermat cubic are constant.** Let $f$ be an entire function and
$g$ a continuous function on $\mathbb{C}$ with $f(z)^3 + g(z)^3 = 1$ for every
$z \in \mathbb{C}$. Then $f$ and $g$ are constant. The source's statement, with $f$ and $g$ both
entire, is the special case.

Source: MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level II (Functions of a complex
variable; Entire and meromorphic functions of one complex variable, and related topics),
`benchmark/level2/ma_proofbench_l2_61.lean` at openbmb/ma-proofbench@31bab4c.
-/
public theorem entire_cube_add_cube_eq_one_const
    (f g : ℂ → ℂ)
    (hf_entire : Differentiable ℂ f)
    (hg_cont : Continuous g)
    (hfg : ∀ z : ℂ, f z ^ (3 : ℕ) + g z ^ (3 : ℕ) = 1) :
    ∃ a b : ℂ, (∀ z : ℂ, f z = a) ∧ (∀ z : ℂ, g z = b) := by
  have hg_entire : Differentiable ℂ g :=
    differentiable_of_pow_three_eq (F := fun z => 1 - f z ^ 3)
      ((differentiable_const 1).sub (hf_entire.pow 3)) hg_cont
      fun z => by show g z ^ 3 = 1 - f z ^ 3; rw [← hfg z]; ring
  let u (z : ℂ) := f z + g z
  have hU : Differentiable ℂ u := hf_entire.add hg_entire
  have hu (z : ℂ) : u z ≠ 0 := by
    intro h
    change f z + g z = 0 at h
    have hg_entire' : g z = -f z := by linear_combination h
    have hc : f z ^ 3 + g z ^ 3 = 0 := by rw [hg_entire']; ring
    exact zero_ne_one (hc.symm.trans (hfg z))
  let h (z : ℂ) := f z / u z
  have hd : Differentiable ℂ h := hf_entire.div hU hu
  have hf_entire' (z : ℂ) : f z = h z * u z := (div_mul_cancel₀ _ (hu z)).symm
  have hg_entire' (z : ℂ) : g z = (1 - h z) * u z := by
    rw [sub_mul, one_mul, ← hf_entire' z]
    dsimp only [u]
    ring
  have hC (z : ℂ) : (h z ^ 3 + (1 - h z) ^ 3) * u z ^ 3 = 1 := calc
    _ = (h z * u z) ^ 3 + ((1 - h z) * u z) ^ 3 := by ring
    _ = 1 := by rw [← hf_entire' z, ← hg_entire' z]; exact hfg z
  obtain ⟨a, b, hab, ha, hb⟩ := exists_two_quadratic_roots
  have hom (c : ℂ) (hc : c ^ 3 + (1 - c) ^ 3 = 0) (z : ℂ) : h z ≠ c := by
    intro hzc
    have Hz := hC z
    rw [hzc, hc, zero_mul] at Hz
    exact zero_ne_one Hz
  have hconst : ∃ c : ℂ, ∀ z, h z = c := by
    by_contra hnc
    exact hab (littlePicard hd hnc (hom a ha) (hom b hb))
  obtain ⟨c, hc⟩ := hconst
  have hnonzero : c ^ 3 + (1 - c) ^ 3 ≠ 0 := by
    intro heq
    have Hz := hC 0
    rw [hc 0, heq, zero_mul] at Hz
    exact zero_ne_one Hz
  have heq (z : ℂ) : u z ^ 3 = u 0 ^ 3 := by
    apply mul_left_cancel₀ hnonzero
    simpa only [hc z, hc 0] using (hC z).trans (hC 0).symm
  have hbounded : IsBounded (Set.range u) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖u 0‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (3 : ℕ) ≠ 0)).mp
    simpa only [norm_pow] using le_of_eq (congrArg norm (heq z))
  obtain ⟨u₀, hu₀⟩ := hU.exists_const_forall_eq_of_bounded hbounded
  exact ⟨c * u₀, (1 - c) * u₀, fun z => by rw [hf_entire' z, hc z, hu₀ z],
    fun z => by rw [hg_entire' z, hc z, hu₀ z]⟩

end MathlibExt.Analysis.Complex.EntireFermatCubicConstantWanted
