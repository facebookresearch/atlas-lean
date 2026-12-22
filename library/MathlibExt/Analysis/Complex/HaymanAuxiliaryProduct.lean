/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.LogDeriv
public import MathlibExt.Analysis.Complex.HaymanAdmissibility
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Order.Filter.AtTopBot.Monoid

/-!
# Hayman auxiliary functions of a product

For entire functions $G$ and $H$ that take positive real values at every sufficiently large real
radius, the Hayman auxiliary functions of the product $GH$ are, at every sufficiently large
radius, the sums of those of $G$ and $H$; so they tend to $+\infty$ when those of $G$ and $H$ do.
-/

public section

namespace MetaMathlibExt

open Filter Topology

-- For an entire `G`, the auxiliary function `haymanAuxiliaryA G` is differentiable, as a real
-- function, at every real `r` with `G r ≠ 0`.
private theorem differentiableAt_haymanAuxiliaryA {G : ℂ → ℂ} (hG : Differentiable ℂ G) {r : ℝ}
    (hr : G r ≠ 0) : DifferentiableAt ℝ (haymanAuxiliaryA G) r := by
  have hof : DifferentiableAt ℝ (fun s : ℝ => (s : ℂ)) r := Complex.ofRealCLM.differentiableAt
  have hG' : DifferentiableAt ℝ (fun s : ℝ => G s) r :=
    ((hG (r : ℂ)).restrictScalars ℝ).comp r hof
  have hdG : DifferentiableAt ℝ (fun s : ℝ => deriv G s) r :=
    (((hG.analyticAt (r : ℂ)).deriv.differentiableAt).restrictScalars ℝ).comp r hof
  have hq : DifferentiableAt ℝ (fun s : ℝ => (s : ℂ) * deriv G s / G s) r :=
    (hof.mul hdG).div hG' hr
  exact Complex.reCLM.differentiableAt.comp r hq

/-- **Hayman auxiliary functions of a product.** Let $G$ and $H$ be entire functions such that,
for every sufficiently large real number $r$, $G(r)$ and $H(r)$ are positive real numbers, and
let $K = GH$. For $F$ one of $G$, $H$ and $K$, write $a_F(r) = \operatorname{Re}(r F'(r)/F(r))$
and $b_F(r) = r\,a_F'(r)$ for the Hayman auxiliary functions of $F$, where $F'$ is the complex
derivative of $F$ and $a_F'$ is the derivative of $a_F$ as a real function of $r$. Then, for
every sufficiently large real number $r$, $a_K(r) = a_G(r) + a_H(r)$ and
$b_K(r) = b_G(r) + b_H(r)$. Consequently, if $a_G$, $b_G$, $a_H$ and $b_H$ all tend to $+\infty$
as $r \to +\infty$, then so do $a_K$ and $b_K$.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§VIII.5.1, equations (47)–(48),
p. 564)][flajolet2009analytic] (not read; unverified). -/
theorem haymanAuxiliary_mul {G H : ℂ → ℂ} (hG : Differentiable ℂ G) (hH : Differentiable ℂ H)
    (hGpos : ∀ᶠ r : ℝ in atTop, 0 < (G r).re ∧ (G r).im = 0)
    (hHpos : ∀ᶠ r : ℝ in atTop, 0 < (H r).re ∧ (H r).im = 0) :
    (∀ᶠ r : ℝ in atTop,
      haymanAuxiliaryA (G * H) r = haymanAuxiliaryA G r + haymanAuxiliaryA H r ∧
        haymanAuxiliaryB (G * H) r = haymanAuxiliaryB G r + haymanAuxiliaryB H r) ∧
      (Tendsto (haymanAuxiliaryA G) atTop atTop → Tendsto (haymanAuxiliaryB G) atTop atTop →
        Tendsto (haymanAuxiliaryA H) atTop atTop → Tendsto (haymanAuxiliaryB H) atTop atTop →
        Tendsto (haymanAuxiliaryA (G * H)) atTop atTop ∧
          Tendsto (haymanAuxiliaryB (G * H)) atTop atTop) := by
  obtain ⟨R, hR⟩ := (hGpos.and hHpos).exists_forall_of_atTop
  have hne : ∀ r : ℝ, R ≤ r → G r ≠ 0 ∧ H r ≠ 0 := fun r hr => by
    obtain ⟨⟨hg, -⟩, hh, -⟩ := hR r hr
    exact ⟨fun h => by simp [h] at hg, fun h => by simp [h] at hh⟩
  -- The first identity, at each `r ≥ R`: the logarithmic derivative of a product.
  have hA : ∀ r : ℝ, R ≤ r →
      haymanAuxiliaryA (G * H) r = haymanAuxiliaryA G r + haymanAuxiliaryA H r := by
    intro r hr
    obtain ⟨hg, hh⟩ := hne r hr
    have hlog := logDeriv_mul (r : ℂ) hg hh (hG r) (hH r)
    have hsplit : (r : ℂ) * deriv (G * H) r / (G * H) r =
        (r : ℂ) * deriv G r / G r + (r : ℂ) * deriv H r / H r := by
      rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, ← logDeriv_apply, ← logDeriv_apply,
        ← logDeriv_apply, hlog, mul_add]
    simp only [haymanAuxiliaryA, hsplit, Complex.add_re]
  -- The second identity, at each `r > R`, where the first holds on a neighbourhood of `r`.
  have hB : ∀ r : ℝ, R < r →
      haymanAuxiliaryB (G * H) r = haymanAuxiliaryB G r + haymanAuxiliaryB H r := by
    intro r hr
    have hev : haymanAuxiliaryA (G * H) =ᶠ[𝓝 r] haymanAuxiliaryA G + haymanAuxiliaryA H :=
      (eventually_gt_nhds hr).mono fun s hs => hA s hs.le
    obtain ⟨hg, hh⟩ := hne r hr.le
    simp only [haymanAuxiliaryB, hev.deriv_eq,
      deriv_add (differentiableAt_haymanAuxiliaryA hG hg) (differentiableAt_haymanAuxiliaryA hH hh),
      mul_add]
  have hev : ∀ᶠ r : ℝ in atTop,
      haymanAuxiliaryA (G * H) r = haymanAuxiliaryA G r + haymanAuxiliaryA H r ∧
        haymanAuxiliaryB (G * H) r = haymanAuxiliaryB G r + haymanAuxiliaryB H r :=
    (eventually_gt_atTop R).mono fun r hr => ⟨hA r hr.le, hB r hr⟩
  refine ⟨hev, fun hAG hBG hAH hBH => ⟨?_, ?_⟩⟩
  · exact (hAG.atTop_add_atTop hAH).congr' (hev.mono fun r h => h.1.symm)
  · exact (hBG.atTop_add_atTop hBH).congr' (hev.mono fun r h => h.2.symm)

end MetaMathlibExt
