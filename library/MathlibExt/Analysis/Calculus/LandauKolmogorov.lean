/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Landau–Kolmogorov inequality on the real line

For a twice differentiable function `f : ℝ → ℝ` whose values and second derivative
are uniformly bounded, the first derivative is uniformly bounded by
`‖f'‖ ≤ √(2 ‖f‖ ‖f''‖)`, i.e. `(f' x)² ≤ 2 M₀ M₂` whenever `|f| ≤ M₀` and
`|f''| ≤ M₂` everywhere. This is the case `n = 2`, `k = 1` of the
Landau–Kolmogorov inequalities; the usual statement for twice continuously
differentiable `f` is the special case. Continuity of `f''` is not needed: the
proof bounds the second-order Taylor remainder at `x ± h` by `M₂ h² / 2` with the
mean value inequality for `f'`, subtracts the two estimates to cancel the
constant term, and optimizes in `h`. The complex-valued case follows by applying
the real case to the real and imaginary parts, with constant `4`.

The module also proves the completed `WantedExt` second-order target, a port of
MA-ProofBench `ma_proofbench_l2_92`, preserving its name, namespace and statement.
This result is not one of the 72 targets of
`v1/Atlas/IntroductionToFunctionalAnalysis`.
-/

@[expose] public section

namespace MetaMathlibExt

open Set

/-- Two-sided difference estimate: `2 * h * |f' x| ≤ 2 * M₀ + h² * M₂`. For `h > 0` it adds the
second-order remainder bounds `|f (x + σ h) - f x - σ h f' x| ≤ M₂ h² / 2` (`σ = ±1`), which follow
from the mean value inequality for `f'` without continuity of `f''`. For `h ≤ 0` the left side is
nonpositive and the right side is nonnegative. -/
private lemma two_sided_bound {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) {M₀ M₂ : ℝ}
    (hM₀ : ∀ x, |f x| ≤ M₀) (hM₂ : ∀ x, |deriv (deriv f) x| ≤ M₂)
    (x : ℝ) {h : ℝ} : 2 * h * |deriv f x| ≤ 2 * M₀ + h ^ 2 * M₂ := by
  have hM₀nn : 0 ≤ M₀ := le_trans (abs_nonneg _) (hM₀ x)
  have hM₂nn : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂ x)
  rcases le_or_gt h 0 with hle | hh
  · have : 2 * h * |deriv f x| ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)
    nlinarith [sq_nonneg h]
  have taylor : ∀ σ : ℝ, |σ| = 1 →
      |f (x + σ * h) - f x - σ * h * deriv f x| ≤ M₂ * h ^ 2 / 2 := by
    intro σ hσ
    let φ : ℝ → ℝ := fun s => f (x + σ * s) - f x - σ * s * deriv f x
    have hφ : ∀ s, HasDerivAt φ (σ * (deriv f (x + σ * s) - deriv f x)) s := by
      intro s
      have h1 : HasDerivAt (fun s => x + σ * s) σ s := by
        simpa using ((hasDerivAt_id s).const_mul σ).const_add x
      have h2 : HasDerivAt (fun s => f (x + σ * s)) (deriv f (x + σ * s) * σ) s :=
        (hf _).hasDerivAt.comp s h1
      have h3 : HasDerivAt (fun s => σ * s * deriv f x) (σ * deriv f x) s := by
        simpa using ((hasDerivAt_id s).const_mul σ).mul_const (deriv f x)
      convert (h2.sub_const (f x)).sub h3 using 1
      ring
    have hbound : ∀ s, |σ * (deriv f (x + σ * s) - deriv f x)| ≤ M₂ * |s| := by
      intro s
      have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f) (s := univ) (x := x)
        (y := x + σ * s) (C := M₂) (fun z _ => hf' z) (fun z _ => hM₂ z) convex_univ trivial
        trivial
      rw [abs_mul, hσ, one_mul]
      simpa [Real.norm_eq_abs, abs_mul, hσ] using this
    have hB : ∀ s, HasDerivAt (fun s : ℝ => M₂ * s ^ 2 / 2) (M₂ * s) s := by
      intro s
      convert ((hasDerivAt_pow 2 s).const_mul M₂).div_const 2 using 1
      ring
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := φ) (a := 0) (b := h)
      (f' := fun s => σ * (deriv f (x + σ * s) - deriv f x))
      (fun s _ => (hφ s).continuousAt.continuousWithinAt)
      (fun s _ => (hφ s).hasDerivWithinAt)
      (B := fun s => M₂ * s ^ 2 / 2) (B' := fun s => M₂ * s)
      (by simp [φ]) hB
      (fun s hs => by
        have := hbound s
        rw [abs_of_nonneg hs.1] at this
        simpa [Real.norm_eq_abs] using this)
      (right_mem_Icc.mpr hh.le)
    simpa [φ, Real.norm_eq_abs] using key
  have e1 := taylor 1 (by simp)
  have e2 := taylor (-1) (by simp)
  have r1 : x + 1 * h = x + h := by ring
  have r2 : x + -1 * h = x - h := by ring
  rw [r1] at e1
  rw [r2] at e2
  obtain ⟨a1, b1⟩ := abs_le.mp e1
  obtain ⟨a2, b2⟩ := abs_le.mp e2
  obtain ⟨a3, b3⟩ := abs_le.mp (hM₀ (x + h))
  obtain ⟨a4, b4⟩ := abs_le.mp (hM₀ (x - h))
  rcases abs_cases (deriv f x) with ⟨hd, -⟩ | ⟨hd, -⟩ <;> rw [hd] <;> nlinarith

/-- If `a * h * |d| ≤ b * M₀` for every `h > 0` (with `a > 0`), then `d = 0`. -/
private lemma eq_zero_of_forall_mul_le {d a b M₀ : ℝ} (ha : 0 < a)
    (key : ∀ h : ℝ, 0 < h → a * h * |d| ≤ b * M₀) : d = 0 := by
  by_contra hd
  have hdpos : 0 < |d| := abs_pos.mpr hd
  have hnn : 0 ≤ b * M₀ := by
    have := key 1 one_pos
    have : 0 ≤ a * 1 * |d| := by positivity
    linarith
  set h := (b * M₀ + 1) / (a * |d|) with hhdef
  have hpos : 0 < h := by positivity
  have hk := key h hpos
  have hEq : a * h * |d| = b * M₀ + 1 := by
    rw [hhdef]
    field_simp
  linarith

/-- Optimization step: from `a * h * |d| ≤ b * M₀ + c * h² * M₂` for all `h > 0` (with `a > 0`),
minimizing over `h` gives `d² ≤ (4 * b * c / a²) * M₀ * M₂`. No sign condition on `b`, `c`, `M₀`
or `M₂` is needed: letting `h → 0⁺` gives `0 ≤ b * M₀`, and a large `h` gives `0 ≤ c * M₂`. -/
private lemma sq_le_of_key {d M₀ M₂ a b c : ℝ} (ha : 0 < a)
    (key : ∀ h : ℝ, 0 < h → a * h * |d| ≤ b * M₀ + c * h ^ 2 * M₂) :
    d ^ 2 ≤ (4 * b * c / a ^ 2) * M₀ * M₂ := by
  set P := b * M₀ with hP
  set Q := c * M₂ with hQ
  have key' : ∀ h : ℝ, 0 < h → a * h * |d| ≤ P + Q * h ^ 2 := fun h hh => by
    have := key h hh; simp only [hP, hQ]; linarith
  have hrw : (4 * b * c / a ^ 2) * M₀ * M₂ = 4 * P * Q / a ^ 2 := by simp only [hP, hQ]; ring
  rw [hrw]
  -- `0 ≤ P`: let `h → 0⁺`.
  have hPnn : 0 ≤ P := by
    have hcont : Continuous fun h : ℝ => P + Q * h ^ 2 - a * h * |d| := by fun_prop
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hge : ∀ᶠ h in nhdsWithin (0:ℝ) (Ioi 0), 0 ≤ P + Q * h ^ 2 - a * h * |d| :=
      eventually_nhdsWithin_of_forall fun h hh => by linarith [key' h hh]
    have := ge_of_tendsto hlim hge
    simpa using this
  -- `0 ≤ Q`: otherwise take `h² = (P + 1) / (-Q)`.
  have hQnn : 0 ≤ Q := by
    by_contra hQneg
    push Not at hQneg
    set h := Real.sqrt ((P + 1) / (-Q))
    have hin : 0 < (P + 1) / (-Q) := div_pos (by linarith) (by linarith)
    have hpos : 0 < h := Real.sqrt_pos_of_pos hin
    have hsq : h ^ 2 = (P + 1) / (-Q) := Real.sq_sqrt hin.le
    have hk := key' h hpos
    rw [hsq] at hk
    have hQne : Q ≠ 0 := hQneg.ne
    have : Q * ((P + 1) / -Q) = -(P + 1) := by field_simp
    have hl : 0 ≤ a * h * |d| := by positivity
    linarith
  rcases eq_or_ne d 0 with hd | hd
  · rw [hd]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  have hdpos : 0 < |d| := abs_pos.mpr hd
  rcases eq_or_lt_of_le hPnn with hP0 | hPpos
  · -- `P = 0`: `a |d| ≤ Q h` for every `h > 0`, impossible.
    exfalso
    set h := a * |d| / (2 * (Q + 1))
    have hpos : 0 < h := by positivity
    have hk := key' h hpos
    rw [← hP0, zero_add] at hk
    have h1 : a * h * |d| = h * (a * |d|) := by ring
    have h2 : Q * h ^ 2 = h * (Q * h) := by ring
    rw [h1, h2] at hk
    have h3 : a * |d| ≤ Q * h := le_of_mul_le_mul_left hk hpos
    have h4 : Q * h < a * |d| := by
      simp only [h]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos ha hdpos]
    linarith
  · -- `P > 0`: take `h = 2P / (a |d|)`.
    set h := 2 * P / (a * |d|)
    have hpos : 0 < h := by positivity
    have hk := key' h hpos
    have had : 0 < a * |d| := mul_pos ha hdpos
    have e1 : a * h * |d| = 2 * P := by simp only [h]; field_simp
    rw [e1] at hk
    have e2 : Q * h ^ 2 = 4 * P ^ 2 * Q / (a * |d|) ^ 2 := by simp only [h]; field_simp; ring
    rw [e2] at hk
    have hk' : P * (a * |d|) ^ 2 ≤ 4 * P ^ 2 * Q := by
      have := (le_div_iff₀ (by positivity : (0:ℝ) < (a * |d|) ^ 2)).mp
        (by linarith : P ≤ 4 * P ^ 2 * Q / (a * |d|) ^ 2)
      linarith
    have hk'' : (a * |d|) ^ 2 ≤ 4 * P * Q := by nlinarith
    rw [le_div_iff₀ (by positivity), ← sq_abs d]
    nlinarith

/-- **Landau–Kolmogorov inequality** on `ℝ` (case `n = 2`, `k = 1`): if `f` and `f'` are
differentiable with `|f| ≤ M₀` and `|f''| ≤ M₂` everywhere, then `(f' x)² ≤ 2 * M₀ * M₂` for
every `x`. The usual statement for twice continuously differentiable `f` is the special case;
continuity of `f''` is not needed. -/
theorem landau_inequality {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) {M₀ M₂ : ℝ}
    (hM₀ : ∀ x, |f x| ≤ M₀) (hM₂ : ∀ x, |deriv (deriv f) x| ≤ M₂) (x : ℝ) :
    (deriv f x) ^ 2 ≤ 2 * M₀ * M₂ := by
  have hM₀nn : 0 ≤ M₀ := le_trans (abs_nonneg _) (hM₀ x)
  have hM₂nn : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂ x)
  rcases eq_or_lt_of_le hM₀nn with hM₀z | -
  · -- `M₀ = 0`: then `f = 0`, so `f' = 0`.
    have hf0 : f = fun _ => 0 := by
      funext y
      have h := hM₀ y
      rw [← hM₀z] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    have hder0 : (deriv (fun _ : ℝ => (0:ℝ)) x) ^ 2 = 0 := by rw [deriv_const]; norm_num
    rw [hf0, hder0]
    positivity
  rcases eq_or_lt_of_le hM₂nn with hM₂z | -
  · -- `M₂ = 0`: the two-sided estimate forces `f' x = 0`.
    have key : ∀ h : ℝ, 0 < h → 2 * h * |deriv f x| ≤ 2 * M₀ := by
      intro h _
      have := two_sided_bound hf hf' hM₀ hM₂ x (h := h)
      rw [← hM₂z] at this
      simpa using this
    have hd0 : deriv f x = 0 :=
      eq_zero_of_forall_mul_le (show (0:ℝ) < 2 by norm_num) key
    rw [hd0]
    norm_num
    positivity
  · have key : ∀ h : ℝ, 0 < h → 2 * h * |deriv f x| ≤ 2 * M₀ + 1 * h ^ 2 * M₂ := by
      intro h _
      have := two_sided_bound hf hf' hM₀ hM₂ x (h := h)
      simpa using this
    have h := sq_le_of_key (d := deriv f x) (M₀ := M₀) (M₂ := M₂) (a := 2) (b := 2) (c := 1)
      (by norm_num) key
    have hfactor : (4 * 2 * 1 / (2:ℝ) ^ 2) * M₀ * M₂ = 2 * M₀ * M₂ := by ring
    rwa [hfactor] at h

/-- Square-root form of the Landau–Kolmogorov inequality, for `f` and `f'` differentiable. -/
theorem landau_inequality_abs {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) {M₀ M₂ : ℝ}
    (hM₀ : ∀ x, |f x| ≤ M₀) (hM₂ : ∀ x, |deriv (deriv f) x| ≤ M₂) (x : ℝ) :
    |deriv f x| ≤ Real.sqrt (2 * M₀ * M₂) := by
  have h := landau_inequality hf hf' hM₀ hM₂ x
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

/-- Derivative of a real linear functional applied to a differentiable function:
`deriv (fun y => L (g y)) x = L (deriv g x)` for `L : ℂ →L[ℝ] ℝ`. -/
private lemma deriv_clm_apply_const {g : ℝ → ℂ} {L : ℂ →L[ℝ] ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun y => L (g y)) x = L (deriv g x) := by
  have h := deriv_clm_apply (c := fun _ => L) (u := g) (differentiableAt_const L) hg
  simpa using h

/-- Landau–Kolmogorov inequality for a real linear functional of a complex-valued
function: if `f : ℝ → ℂ` and `f'` are differentiable with `‖f‖ ≤ M₀` and
`‖f''‖ ≤ M₂` everywhere, and `L : ℂ →L[ℝ] ℝ` satisfies `|L z| ≤ ‖z‖` for all `z`,
then `(L (f' x))² ≤ 2 * M₀ * M₂` for every `x`. -/
private lemma landau_inequality_clm {f : ℝ → ℂ} (hdiff : Differentiable ℝ f)
    (hdiff' : Differentiable ℝ (deriv f)) {M₀ M₂ : ℝ}
    (hM₀ : ∀ x, ‖f x‖ ≤ M₀) (hM₂ : ∀ x, ‖deriv (deriv f) x‖ ≤ M₂)
    {L : ℂ →L[ℝ] ℝ} (hL : ∀ z, |L z| ≤ ‖z‖) (x : ℝ) :
    (L (deriv f x)) ^ 2 ≤ 2 * M₀ * M₂ := by
  -- The derivative of `L ∘ f` is `L ∘ f'`, and likewise for the second derivative.
  have hderiv : deriv (fun y => L (f y)) = fun y => L (deriv f y) :=
    funext fun y => deriv_clm_apply_const (hdiff y)
  have hLf : Differentiable ℝ (fun y => L (f y)) := L.differentiable.comp hdiff
  have hLf' : Differentiable ℝ (deriv fun y => L (f y)) := by
    rw [hderiv]
    exact L.differentiable.comp hdiff'
  have hderiv2 : ∀ y, deriv (deriv fun z => L (f z)) y = L (deriv (deriv f) y) := by
    intro y
    rw [hderiv]
    exact deriv_clm_apply_const (hdiff' y)
  -- Bounds for `L ∘ f` and its second derivative.
  have hM₀L : ∀ y, |L (f y)| ≤ M₀ := fun y => (hL (f y)).trans (hM₀ y)
  have hM₂L : ∀ y, |deriv (deriv fun z => L (f z)) y| ≤ M₂ := by
    intro y
    rw [hderiv2 y]
    exact (hL _).trans (hM₂ y)
  have h := landau_inequality hLf hLf' hM₀L hM₂L x
  rwa [hderiv] at h

/-- **Landau–Kolmogorov inequality, complex-valued case** (constant `4`): if
`f : ℝ → ℂ` and `f'` are differentiable with `‖f‖ ≤ M₀` and `‖f''‖ ≤ M₂`
everywhere, then `‖f' x‖² ≤ 4 * M₀ * M₂` for every `x`. The case of twice
continuously differentiable `f` is a special case. The constant `4` comes from
applying the real inequality to the real and imaginary parts and adding. -/
theorem landau_inequality_complex {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) {M₀ M₂ : ℝ}
    (hM₀ : ∀ x, ‖f x‖ ≤ M₀) (hM₂ : ∀ x, ‖deriv (deriv f) x‖ ≤ M₂) (x : ℝ) :
    ‖deriv f x‖ ^ 2 ≤ 4 * M₀ * M₂ := by
  have hre := landau_inequality_clm hf hf' hM₀ hM₂ (L := Complex.reCLM)
    Complex.abs_re_le_norm x
  have him := landau_inequality_clm hf hf' hM₀ hM₂ (L := Complex.imCLM)
    Complex.abs_im_le_norm x
  rw [Complex.reCLM_apply] at hre
  rw [Complex.imCLM_apply] at him
  have hnorm : ‖deriv f x‖ ^ 2 = (deriv f x).re ^ 2 + (deriv f x).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm]
  linarith

end MetaMathlibExt

/-
# Landau's inequality M_1 ≤ 2√(M_0 M_2)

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

Attribution and modification notice: the statement below is taken from openbmb/ma-proofbench at
commit 31bab4c78fd1b0c464e767d62e9202163d1e9029, `benchmark/level2/ma_proofbench_l2_92.lean`
(MA-ProofBench, L. Pu et al., *MA-ProofBench: A Two-Tiered Evaluation of LLMs for Theorem
Proving in Mathematical Analysis*, arXiv:2606.13782; byte-identical to the Hugging Face dataset
openbmb/MA-ProofBench), distributed under the MIT License above. Changes made: converted
`theorem ma_proofbench_l2_92 … := by sorry` into the Batteries `theorem_wanted`
`bddAbove_abs_deriv_and_iSup_le_two_mul_sqrt`; moved the informal problem statement docstring
onto it and placed the declarations in namespace
`MathlibExt.Analysis.Calculus.LandauKolmogorovSecondOrderWanted`; replaced `import Mathlib` by
`public import Mathlib` under the module system.
-/

/-
Additional modification for this completed port: the existing deferred declaration
is now a proved corollary of `MetaMathlibExt.landau_inequality`. Its name,
namespace, problem docstring, binders and statement are unchanged. The notice
above records the original deferred port; this module supplies its imports in
place of the former full Mathlib/ProofWanted imports and supplies the proof below.
-/

namespace MathlibExt.Analysis.Calculus.LandauKolmogorovSecondOrderWanted

/-- For $f \in C^2(\mathbb{R})$, let $M_k = \sup_x |f^{(k)}(x)|$.
Prove that $M_1 \le 2\sqrt{M_0 M_2}$.

Source: MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level II (Real functions; Inequalities
in real analysis), `benchmark/level2/ma_proofbench_l2_92.lean` at openbmb/ma-proofbench@31bab4c.
-/
public theorem bddAbove_abs_deriv_and_iSup_le_two_mul_sqrt
    (f : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f)
    (M : ℕ → ℝ)
    (hM : M = fun k => ⨆ x : ℝ, |iteratedDeriv k f x|)
    (hB0 : BddAbove (Set.range (fun x : ℝ => |iteratedDeriv 0 f x|)))
    (hB2 : BddAbove (Set.range (fun x : ℝ => |iteratedDeriv 2 f x|))) :
    BddAbove (Set.range (fun x : ℝ => |iteratedDeriv 1 f x|)) ∧
      M 1 ≤ 2 * Real.sqrt (M 0 * M 2) := by
  subst M
  let M₀ := ⨆ x : ℝ, |iteratedDeriv 0 f x|
  let M₂ := ⨆ x : ℝ, |iteratedDeriv 2 f x|
  have hM₀ : ∀ x : ℝ, |f x| ≤ M₀ := by
    intro x
    simpa only [M₀, iteratedDeriv_zero] using le_ciSup hB0 x
  have htwo : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hM₂ : ∀ x : ℝ, |deriv (deriv f) x| ≤ M₂ := by
    intro x
    simpa only [M₂, htwo] using le_ciSup hB2 x
  have hprod : 0 ≤ M₀ * M₂ :=
    mul_nonneg ((abs_nonneg (f 0)).trans (hM₀ 0))
      ((abs_nonneg (deriv (deriv f) 0)).trans (hM₂ 0))
  have hbound : ∀ x : ℝ, |iteratedDeriv 1 f x| ≤ 2 * Real.sqrt (M₀ * M₂) := by
    intro x
    rw [iteratedDeriv_one]
    have hsq := MetaMathlibExt.landau_inequality (hf.differentiable (by simp))
      ((ContDiff.deriv' (show ContDiff ℝ (1 + 1) f from hf)).differentiable (by simp)) hM₀ hM₂ x
    have hle : |deriv f x| ^ 2 ≤ (2 * Real.sqrt (M₀ * M₂)) ^ 2 := by
      nlinarith [Real.sq_sqrt hprod, sq_abs (deriv f x)]
    exact le_of_sq_le_sq hle (by positivity)
  refine ⟨⟨2 * Real.sqrt (M₀ * M₂), ?_⟩, ciSup_le hbound⟩
  rintro _ ⟨x, rfl⟩
  exact hbound x

end MathlibExt.Analysis.Calculus.LandauKolmogorovSecondOrderWanted
