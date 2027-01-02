/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Avila-Jitomirskaya Ten Martini Problem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Analysis.TenMartini` — ten_martini_problem (manifest `manifests/problems/ten_martini_problem.toml`, rev 1, submitter Kim Morrison, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Analysis.TenMartiniWanted` namespace. Mathematical
statements are unchanged. Source: A. Avila and S. Jitomirskaya, 'The Ten Martini Problem', Ann. of Math. 170 (2009), 303-342, https://doi.org/10.4007/annals.2009.170.303.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.ApproximateDuality
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.SpectrumPerfect

@[expose] public section

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

open Set

/- Points of the spectrum of an almost Mathieu operator are approximate eigenvalues. -/
private theorem isApproxEnergy_of_mem_spectrum {lam α θ e : ℝ}
    (he : (e : ℂ) ∈ spectrum ℂ (schrOp (amoPot lam α θ))) : IsApproxEnergy (amoV lam) α e := by
  intro τ hτ
  by_contra hcon
  push Not at hcon
  refine notMem_spectrum_of_bounded_below (isSelfAdjoint_schrOp (abs_amoPot_le lam α θ)) hτ
    (fun u ↦ ?_) he
  by_cases hu : u = 0
  · simp [hu]
  · exact (hcon θ u hu).le

/- For irrational frequency and nonzero coupling the spectrum of the almost Mathieu operator
contains no interval. -/
private theorem false_of_interval_subset_spectrum {lam α θ : ℝ} (hl : lam ≠ 0) (hα : Irrational α)
    {a b : ℝ} (hab : a < b)
    (h : ∀ e ∈ Icc a b, (e : ℂ) ∈ spectrum ℂ (schrOp (amoPot lam α θ))) : False := by
  have h1 : ∀ e ∈ Icc a b, IsApproxEnergy (amoV |lam|) α e := by
    intro e he
    have h2 := isApproxEnergy_of_mem_spectrum (h e he)
    rcases abs_cases lam with ⟨h3, -⟩ | ⟨h3, -⟩
    · rwa [h3]
    · rw [h3]; exact h2.neg
  have h0 : 0 < |lam| := abs_pos.mpr hl
  rcases le_or_gt |lam| 1 with h3 | h3
  · exact false_of_interval h0 h3 hα hab h1
  · refine false_of_interval (lam := 1 / |lam|) (a := a / |lam|) (b := b / |lam|) (by positivity)
      (by rw [div_le_one h0]; exact h3.le) hα (by gcongr) fun e he ↦ ?_
    have h5 : e * |lam| ∈ Icc a b := ⟨(div_le_iff₀ h0).mp he.1, (le_div_iff₀ h0).mp he.2⟩
    have h6 := (h1 _ h5).dual h0
    rwa [mul_div_cancel_right₀ _ h0.ne'] at h6

/-- The spectrum of the almost Mathieu operator is real, for every coupling, frequency and phase. -/
theorem im_eq_zero_of_mem_spectrum {lam α θ : ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (schrOp (amoPot lam α θ))) : z.im = 0 :=
  (isSelfAdjoint_schrOp (abs_amoPot_le lam α θ)).im_eq_zero_of_mem_spectrum hz

private theorem ofReal_re_of_mem_spectrum {lam α θ : ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (schrOp (amoPot lam α θ))) : ((z.re : ℝ) : ℂ) = z := by
  apply Complex.ext
  · simp
  · simp [im_eq_zero_of_mem_spectrum hz]

/-- For irrational frequency, every coupling and every phase the spectrum of the almost Mathieu
operator is perfect. -/
theorem perfect_spectrum {lam α : ℝ} (hα : Irrational α) (θ : ℝ) :
    Perfect (spectrum ℂ (schrOp (amoPot lam α θ))) := by
  refine ⟨spectrum.isClosed _, fun z hz ↦ ?_⟩
  by_contra hacc
  rw [accPt_iff_frequently, Filter.not_frequently] at hacc
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hacc
  have hzr := ofReal_re_of_mem_spectrum hz
  refine not_isolated (e := z.re) hα (by rw [hzr]; exact hz) hr fun s hs hsr ↦ ?_
  by_contra hne
  refine h (y := (s : ℂ)) ?_ ⟨fun h2 ↦ hne ?_, hs⟩
  · rw [← hzr, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hsr
  · rw [← h2, Complex.ofReal_re]

/-- For irrational frequency, nonzero coupling and every phase the spectrum of the almost Mathieu
operator is totally disconnected. -/
theorem isTotallyDisconnected_spectrum {lam α : ℝ} (hl : lam ≠ 0) (hα : Irrational α) (θ : ℝ) :
    IsTotallyDisconnected (spectrum ℂ (schrOp (amoPot lam α θ))) := by
  intro t ht hpre
  have key : ∀ x ∈ t, ∀ y ∈ t, ¬ x.re < y.re := by
    intro x hx y hy hlt
    have h1 : Icc x.re y.re ⊆ Complex.re '' t :=
      (hpre.image _ Complex.continuous_re.continuousOn).Icc_subset (mem_image_of_mem _ hx)
        (mem_image_of_mem _ hy)
    refine false_of_interval_subset_spectrum (θ := θ) hl hα hlt fun e he ↦ ?_
    obtain ⟨z, hz, rfl⟩ := h1 he
    rw [ofReal_re_of_mem_spectrum (ht hz)]
    exact ht hz
  intro x hx y hy
  rw [← ofReal_re_of_mem_spectrum (ht hx), ← ofReal_re_of_mem_spectrum (ht hy)]
  congr 1
  exact le_antisymm (not_lt.mp (key y hy x hx)) (not_lt.mp (key x hx y hy))

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu

namespace MathlibExt.Analysis.TenMartiniWanted
namespace Analysis.TenMartini

/-!
# The Ten Martini Problem

Avila and Jitomirskaya proved that the spectrum of the almost Mathieu
operator is a Cantor set for every irrational frequency and every nonzero
coupling constant.

The operator acts on `l^2(Z)` by

`(H u)(n) = u(n+1) + u(n-1) + 2 lambda cos(2 pi (theta + n alpha)) u(n)`.

We specify this coordinate formula transparently and ask for construction of
the bounded operator as part of the theorem, so the spectral conclusion does
not rest on an existence hypothesis.
-/

open Set
open MathlibExt.Analysis.OperatorTheory.AlmostMathieu

set_option linter.dupNamespace false in
/-- **The sequence space $\ell^2(\mathbb{Z})$.** We write $\ell^2(\mathbb{Z})$ for the Hilbert
space of square-summable sequences $(u_n)_{n \in \mathbb{Z}}$ of complex numbers. -/
abbrev EllTwo : Type := lp (fun _ : ℤ => ℂ) 2

set_option linter.dupNamespace false in
/-- **Almost Mathieu operator.** Let $\alpha$, $\lambda$ and $\theta$ be real numbers. A bounded
complex-linear operator $H$ on $\ell^2(\mathbb{Z})$ is an almost Mathieu operator with frequency
$\alpha$, coupling $\lambda$ and phase $\theta$ when, for every $u \in \ell^2(\mathbb{Z})$ and
every $n \in \mathbb{Z}$,

$$(Hu)(n) = u(n+1) + u(n-1) + 2\lambda \cos(2\pi(\theta + n\alpha))\, u(n).$$
-/
def IsAlmostMathieuOperator (α coupling θ : ℝ) (H : EllTwo →L[ℂ] EllTwo) : Prop :=
  ∀ (u : EllTwo) (n : ℤ),
    H u n =
      u (n + 1) + u (n - 1) +
        ((2 * coupling * Real.cos (2 * Real.pi * (θ + (n : ℝ) * α) : ℝ) : ℂ) * u n)

/- **Avila-Jitomirskaya Ten Martini theorem.** For irrational frequency
and nonzero coupling, the spectrum of the almost Mathieu operator is a
Cantor set. Here this means nonempty, compact, perfect, and totally
disconnected. -/
set_option linter.dupNamespace false in
/-- **Ten Martini theorem (Avila–Jitomirskaya).** Let $\alpha$, $\lambda$ and $\theta$ be real
numbers with $\alpha$ irrational and $\lambda \neq 0$. Then there is an almost Mathieu operator $H$
on $\ell^2(\mathbb{Z})$ with frequency $\alpha$, coupling $\lambda$ and phase $\theta$, and the
spectrum of $H$ is nonempty, compact, perfect and totally disconnected, that is, a Cantor set.

Source: A. Avila and S. Jitomirskaya, 'The Ten Martini Problem', Ann. of Math. 170 (2009), 303-342,
https://doi.org/10.4007/annals.2009.170.303. Via leanprover/lean-eval@38361be, problem
`ten_martini_problem`. -/
theorem ten_martini_problem (α coupling θ : ℝ)
    (hα : Irrational α) (hcoupling : coupling ≠ 0) :
    ∃ H : EllTwo →L[ℂ] EllTwo,
      IsAlmostMathieuOperator α coupling θ H ∧
        (spectrum ℂ H).Nonempty ∧
        IsCompact (spectrum ℂ H) ∧
        Perfect (spectrum ℂ H) ∧
        IsTotallyDisconnected (spectrum ℂ H) := by
  have : Nontrivial EllTwo := by
    refine ⟨lp.single 2 0 1, 0, fun h ↦ ?_⟩
    have h2 := congrArg (fun u : EllTwo ↦ u 0) h
    simp at h2
  refine ⟨schrOp (amoPot coupling α θ), fun u n ↦ ?_, spectrum.nonempty _, spectrum.isCompact _,
    perfect_spectrum hα θ, isTotallyDisconnected_spectrum hcoupling hα θ⟩
  rw [schrOp_apply (abs_amoPot_le coupling α θ), amoPot, amoV]
  push_cast
  ring

end Analysis.TenMartini

end MathlibExt.Analysis.TenMartiniWanted
