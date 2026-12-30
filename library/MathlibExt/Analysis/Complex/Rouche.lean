/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import MathlibExt.Analysis.Complex.ArgumentPrinciple

/-!
# Rouché's theorem for the disc

Compares zero counts for analytic functions on a disc and for meromorphic functions
in normal form with an analytic perturbation.
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex.Rouche

private theorem aux_sphere_ne_zero {c : ℂ} {R : ℝ}
    {f g : ℂ → ℂ}
    (hfg : ∀ z ∈ Metric.sphere c R, ‖g z‖ < ‖f z‖) :
    (∀ z ∈ Metric.sphere c R, f z ≠ 0) ∧
    (∀ z ∈ Metric.sphere c R, (fun z => f z + g z) z ≠ 0) := by
  constructor
  · intro z hz hfz
    have h := hfg z hz
    rw [hfz, norm_zero] at h
    have hnn := norm_nonneg (g z)
    linarith
  · intro z hz hFz
    have h := hfg z hz
    simp only at hFz
    have hle : ‖f z‖ ≤ ‖f z + g z‖ + ‖g z‖ := by
      calc ‖f z‖ = ‖(f z + g z) - g z‖ := by ring_nf
        _ ≤ ‖f z + g z‖ + ‖g z‖ := norm_sub_le _ _
    rw [hFz, norm_zero, zero_add] at hle
    linarith

private theorem aux_step {c : ℂ} {R : ℝ} (hR : 0 < R) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.sphere c R))
    (hg : AnalyticOnNhd ℂ g (Metric.sphere c R))
    (hfg : ∀ z ∈ Metric.sphere c R, ‖g z‖ < ‖f z‖) :
    ∮ z in C(c, R), deriv (fun z => f z + g z) z / ((fun z => f z + g z) z)
    = ∮ z in C(c, R), deriv f z / f z := by
  obtain ⟨hf0, hF0⟩ := aux_sphere_ne_zero hfg
  have hF : AnalyticOnNhd ℂ (fun z => f z + g z) (Metric.sphere c R) :=
    hf.add hg
  have hcontF : ContinuousOn
      (fun z => deriv (fun z => f z + g z) z / ((fun z => f z + g z) z))
      (Metric.sphere c R) :=
    hF.deriv.continuousOn.div hF.continuousOn hF0
  have hcontf : ContinuousOn (fun z => deriv f z / f z) (Metric.sphere c R) :=
    hf.deriv.continuousOn.div hf.continuousOn hf0
  have hintF : CircleIntegrable
      (fun z => deriv (fun z => f z + g z) z / ((fun z => f z + g z) z)) c R :=
    ContinuousOn.circleIntegrable hR.le hcontF
  have hintf : CircleIntegrable (fun z => deriv f z / f z) c R :=
    ContinuousOn.circleIntegrable hR.le hcontf
  have hH : ∀ z ∈ Metric.sphere c R,
      HasDerivWithinAt (fun z => Complex.log (1 + g z / f z))
        (deriv (fun z => f z + g z) z / ((fun z => f z + g z) z) - deriv f z / f z)
        (Metric.sphere c R) z := by
    intro z hz
    have hfz : f z ≠ 0 := hf0 z hz
    have hFz : (fun z => f z + g z) z ≠ 0 := hF0 z hz
    have hFz' : f z + g z ≠ 0 := hF0 z hz
    have hfA : AnalyticAt ℂ f z := hf z hz
    have hgA : AnalyticAt ℂ g z := hg z hz
    have hug : ‖g z / f z‖ < 1 := by
      have hfp : 0 < ‖f z‖ :=
        lt_of_le_of_lt (norm_nonneg _) (hfg z hz)
      rw [norm_div, div_lt_one hfp]
      exact hfg z hz
    have hRe : (0 : ℝ) < ((1 : ℂ) + g z / f z).re := by
      rw [Complex.add_re, Complex.one_re]
      have habs := Complex.abs_re_le_norm (g z / f z)
      rw [abs_le] at habs
      linarith [hug, habs.1]
    have hmem : (1 : ℂ) + g z / f z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_not_le_zero, Complex.nonpos_iff]
      rintro ⟨hle, -⟩
      linarith
    have h1une : (1 : ℂ) + g z / f z ≠ 0 :=
      Complex.slitPlane_ne_zero hmem
    have hderivu : HasDerivAt (fun z => g z / f z)
        ((deriv g z * f z - g z * deriv f z) / (f z) ^ 2) z :=
      (hgA.differentiableAt.hasDerivAt).div (hfA.differentiableAt.hasDerivAt) hfz
    have hderivu1 : HasDerivAt (fun z => 1 + g z / f z)
        ((deriv g z * f z - g z * deriv f z) / (f z) ^ 2) z :=
      hderivu.const_add 1
    have hlogc : HasDerivAt (Complex.log ∘ (fun z => 1 + g z / f z))
        (((1 : ℂ) + g z / f z)⁻¹
          * ((deriv g z * f z - g z * deriv f z) / (f z) ^ 2)) z :=
      (Complex.hasDerivAt_log hmem).comp z hderivu1
    have hlog : HasDerivAt (fun z => Complex.log (1 + g z / f z))
        (((1 : ℂ) + g z / f z)⁻¹
          * ((deriv g z * f z - g z * deriv f z) / (f z) ^ 2)) z := hlogc
    have hFderiv : HasDerivAt (fun z => f z + g z) (deriv f z + deriv g z) z :=
      (hfA.differentiableAt.hasDerivAt).add (hgA.differentiableAt.hasDerivAt)
    have hderivF : deriv (fun z => f z + g z) z = deriv f z + deriv g z :=
      hFderiv.deriv
    have hval : ((1 : ℂ) + g z / f z)⁻¹
          * ((deriv g z * f z - g z * deriv f z) / (f z) ^ 2)
        = deriv (fun z => f z + g z) z / ((fun z => f z + g z) z)
          - deriv f z / f z := by
      rw [hderivF]
      field_simp
      ring
    rw [hval] at hlog
    exact hlog.hasDerivWithinAt
  have hD0 : ∮ z in C(c, R),
        (deriv (fun z => f z + g z) z / ((fun z => f z + g z) z) - deriv f z / f z)
      = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR.le (fun z hz => hH z hz)
  have hsub : (∮ z in C(c, R), deriv (fun z => f z + g z) z / ((fun z => f z + g z) z))
      - (∮ z in C(c, R), deriv f z / f z) = 0 := by
    have h1 := circleIntegral.integral_sub hintF hintf
    rw [← h1]
    exact hD0
  exact sub_eq_zero.mp hsub

/--
**Rouché's theorem on a disc.** Let $c \in \mathbb{C}$ and $R > 0$, and let $f$ and $g$ be analytic
at every point of the closed disc $|z - c| \le R$. If $|g(z)| < |f(z)|$ for every $z$ on the circle
$|z - c| = R$, then $f$ and $f + g$ have the same number of zeros in the open disc $|z - c| < R$,
counted with multiplicity: the divisors of $f$ and of $f + g$ on the open disc have equal sums.

Source: E. Rouché, Mémoire sur la série de Lagrange, J. École Polytechnique 22 (1862), 193-224

Proves `Wanted` entry `rouche_closedBall`.
-/
theorem rouche_closedBall
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c R))
    (hfg : ∀ z ∈ Metric.sphere c R, ‖g z‖ < ‖f z‖) :
    ∑ᶠ z, MeromorphicOn.divisor f (Metric.ball c R) z =
    ∑ᶠ z, MeromorphicOn.divisor (fun z => f z + g z) (Metric.ball c R) z := by
  obtain ⟨hf0, hF0⟩ := aux_sphere_ne_zero hfg
  have hF : AnalyticOnNhd ℂ (f + g) (Metric.closedBall c R) := hf.add hg
  obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (x := c)).mpr hR.le
  have horders {q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q (Metric.closedBall c R))
      (hq0 : ∀ z ∈ Metric.sphere c R, q z ≠ 0) :
      (∀ z ∈ Metric.closedBall c R, meromorphicOrderAt q z ≠ ⊤) ∧
      (∀ z ∈ Metric.sphere c R, MeromorphicOn.divisor q (Metric.closedBall c R) z = 0) := by
    have hord (z : ℂ) (hz : z ∈ Metric.sphere c R) : meromorphicOrderAt q z = 0 :=
      (hq z (Metric.sphere_subset_closedBall hz)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
        (hq0 z hz)
    constructor
    · intro z hz
      exact hq.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
        Metric.isPreconnected_closedBall (Metric.sphere_subset_closedBall hw) hz
        ((hord w hw).trans_ne WithTop.zero_ne_top)
    · intro z hz
      rw [hq.meromorphicOn.divisor_apply (Metric.sphere_subset_closedBall hz), hord z hz,
        WithTop.untop₀_zero]
  obtain ⟨hft, hfb⟩ := horders hf hf0
  obtain ⟨hFt, hFb⟩ := horders hF hF0
  have hEq := aux_step hR (hf.mono Metric.sphere_subset_closedBall)
    (hg.mono Metric.sphere_subset_closedBall) hfg
  change (∮ z in C(c, R), logDeriv (f + g) z) = (∮ z in C(c, R), logDeriv f z) at hEq
  rw [ArgumentPrinciple.argumentPrinciple_closedBall_general hR hF.meromorphicOn hFt hFb,
    ArgumentPrinciple.argumentPrinciple_closedBall_general hR hf.meromorphicOn hft hfb] at hEq
  exact Int.cast_injective (mul_left_cancel₀ Complex.two_pi_I_ne_zero hEq.symm)

open Set Metric MeromorphicOn

/-- No order on the boundary contributes to the closed-disc divisor sum. -/
private theorem signedSum_closedBall_eq_ball {f : ℂ → ℂ} {R : ℝ}
    (hf : MeromorphicOn f (closedBall 0 R))
    (hbd : ∀ z ∈ sphere 0 R, divisor f (closedBall 0 R) z = 0) :
    (∑ᶠ z, divisor f (closedBall 0 R) z) = ∑ᶠ z, divisor f (ball 0 R) z := by
  classical
  apply finsum_congr
  intro z
  rw [← hf.divisor_restrict ball_subset_closedBall, Function.locallyFinsuppWithin.restrict_apply]
  by_cases hz : z ∈ ball (0 : ℂ) R
  · rw [ite_eq_left hz]
  · rw [ite_eq_right hz]
    by_cases hz' : z ∈ closedBall (0 : ℂ) R
    · exact hbd z (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz')
        (not_lt.mp (fun h => hz (mem_ball.mpr h)))))
    · exact (divisor f (closedBall 0 R)).apply_eq_zero_of_notMem hz'

/-- Split a finite divisor sum into its zero and pole counts. -/
private theorem signedSum_eq_pos_sub_neg {U : Set ℂ} (hU : IsCompact U)
    (D : Function.locallyFinsuppWithin U ℤ) :
    (∑ᶠ z, D z) = (∑ᶠ z, D⁺ z) - ∑ᶠ z, D⁻ z := by
  have hp : Function.HasFiniteSupport (fun z => D⁺ z) := (D.finiteSupport hU).subset fun z hz => by
    rw [Function.mem_support] at hz ⊢
    intro h
    exact hz (by simp [h])
  have hn : Function.HasFiniteSupport (fun z => D⁻ z) := (D.finiteSupport hU).subset fun z hz => by
    rw [Function.mem_support] at hz ⊢
    intro h
    exact hz (by simp [h])
  rw [← finsum_sub_distrib hp hn]
  exact finsum_congr fun z => by
    simp only [Function.locallyFinsuppWithin.posPart_apply,
      Function.locallyFinsuppWithin.negPart_apply, posPart_sub_negPart]

end MathlibExt.Analysis.Complex.Rouche

namespace MathlibExt.Analysis.RoucheWanted.ComplexAnalysis

open Set Metric MeromorphicOn
open MathlibExt.Analysis.Complex.Rouche
  (aux_sphere_ne_zero aux_step signedSum_closedBall_eq_ball signedSum_eq_pos_sub_neg)

/-
LeanEval attribution for `rouche_zero_count_eq`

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.ComplexAnalysis.Rouche` —
rouche_zero_count_eq (manifest `manifests/problems/rouche_zero_count_eq.toml`, rev 1, submitter Kim
Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. The ATLAS import changed the namespace and converted the LeanEval marker to
`theorem_wanted`. This revision preserves the statement and its audited docstring, and replaces
the wanted declaration with a proof using the existing circle comparison and argument principle.
-/

/-- **Rouché's theorem.** Let $R > 0$, let $f : \mathbb{C} \to \mathbb{C}$ be meromorphic on
$\mathbb{C}$ and in normal form (at every point $f$ is either analytic, or has a pole and takes
the value $0$ there), and let $g : \mathbb{C} \to \mathbb{C}$ be analytic on $\mathbb{C}$.
If $|g(z)| < |f(z)|$ for every $z$ with $|z| = R$, then $f + g$ and $f$ have the same number
of zeros in the closed disk $|z| \le R$, counted with multiplicity: the sum over the points of
the disk of the positive part of the order of $f + g$ equals the same sum for $f$.

Source: E. Rouché, *Mémoire sur la série de Lagrange*, J. École Polytechnique 22 (1862)
(Rouché's theorem). Via leanprover/lean-eval@38361be, problem `rouche`. -/
public theorem rouche_zero_count_eq
    {f g : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R)
    (hf : MeromorphicNFOn f Set.univ)
    (hg : AnalyticOn ℂ g Set.univ)
    (hbound : ∀ z : ℂ, ‖z‖ = R → ‖g z‖ < ‖f z‖) :
    (∑ᶠ z, ((divisor (f + g) (Metric.closedBall 0 R))⁺) z) =
      (∑ᶠ z, ((divisor f (Metric.closedBall 0 R))⁺) z) := by
  have hfg (z : ℂ) (hz : z ∈ sphere 0 R) : ‖g z‖ < ‖f z‖ :=
    hbound z (by simpa only [mem_sphere, dist_zero_right] using hz)
  obtain ⟨hf0, hF0⟩ := aux_sphere_ne_zero hfg
  have hgA : AnalyticOnNhd ℂ g univ := isOpen_univ.analyticOn_iff_analyticOnNhd.mp hg
  have hfA : AnalyticOnNhd ℂ f (sphere 0 R) := by
    intro z hz
    have hnf := hf (mem_univ z)
    exact hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (hnf.meromorphicOrderAt_eq_zero_iff.mpr (hf0 z hz)).symm.le
  have hFs : AnalyticOnNhd ℂ (f + g) (sphere 0 R) :=
    hfA.add (hgA.mono (subset_univ _))
  have hmerof : MeromorphicOn f univ := hf.meromorphicOn
  have hmeroF : MeromorphicOn (f + g) univ := hmerof.add hgA.meromorphicOn
  have hord (q : ℂ → ℂ) (hq : AnalyticOnNhd ℂ q (sphere 0 R))
      (hq0 : ∀ z ∈ sphere 0 R, q z ≠ 0) (z : ℂ) (hz : z ∈ sphere 0 R) :
      meromorphicOrderAt q z = 0 := by
    have ha := hq z hz
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr (hq0 z hz), ENat.map_zero]
    simp
  obtain ⟨z₀, hz₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : ℂ))).mpr hR.le
  have ht (q : ℂ → ℂ) (hq : MeromorphicOn q univ) (hq₀ : meromorphicOrderAt q z₀ = 0)
      (z : ℂ) : meromorphicOrderAt q z ≠ ⊤ :=
    hq.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ z₀) (mem_univ z)
      (by rw [hq₀]; exact WithTop.zero_ne_top)
  have hbd (q : ℂ → ℂ) (hq : MeromorphicOn q (closedBall 0 R))
      (horder : ∀ z ∈ sphere 0 R, meromorphicOrderAt q z = 0) (z : ℂ) (hz : z ∈ sphere 0 R) :
      divisor q (closedBall 0 R) z = 0 := by
    rw [MeromorphicOn.divisor_apply hq (sphere_subset_closedBall hz), horder z hz]
    simp
  have hfM := hmerof.mono_set (subset_univ (closedBall 0 R))
  have hFM := hmeroF.mono_set (subset_univ (closedBall 0 R))
  have hbf := hbd f hfM (hord f hfA hf0)
  have hbF := hbd (f + g) hFM (hord (f + g) hFs hF0)
  have haf := MathlibExt.Analysis.Complex.ArgumentPrinciple.argumentPrinciple_closedBall_general
    hR hfM (fun z _ => ht f hmerof (hord f hfA hf0 z₀ hz₀) z) hbf
  have haF := MathlibExt.Analysis.Complex.ArgumentPrinciple.argumentPrinciple_closedBall_general
    hR hFM (fun z _ => ht (f + g) hmeroF (hord (f + g) hFs hF0 z₀ hz₀) z) hbF
  -- Compare signed counts using only analyticity on the boundary.
  have hi := aux_step hR hfA (hgA.mono (subset_univ _)) hfg
  change (∮ z in C(0, R), logDeriv (f + g) z) = (∮ z in C(0, R), logDeriv f z) at hi
  rw [haF, haf] at hi
  have hsignedOpen : (∑ᶠ z, divisor (f + g) (ball 0 R) z) = ∑ᶠ z, divisor f (ball 0 R) z :=
    Int.cast_injective (mul_left_cancel₀ Complex.two_pi_I_ne_zero hi)
  have hsigned :
      (∑ᶠ z, divisor (f + g) (closedBall 0 R) z) = ∑ᶠ z, divisor f (closedBall 0 R) z := by
    rw [signedSum_closedBall_eq_ball hFM hbF, signedSum_closedBall_eq_ball hfM hbf]
    exact hsignedOpen
  -- The pole counts cancel because the perturbation is analytic.
  have hc := isCompact_closedBall (0 : ℂ) R
  rw [signedSum_eq_pos_sub_neg hc (divisor (f + g) (closedBall 0 R)),
    signedSum_eq_pos_sub_neg hc (divisor f (closedBall 0 R)),
    negPart_divisor_add_of_analyticNhdOn_right hfM (hgA.mono (subset_univ _))] at hsigned
  omega

end MathlibExt.Analysis.RoucheWanted.ComplexAnalysis
