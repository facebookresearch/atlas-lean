/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean fitness is affine in the inbreeding coefficient

For real numbers $p$ and $F$, with $q = 1 - p$, weight the genotypes $AA$, $Aa$, $aa$ by
$p^2 + Fpq$, $2pq(1 - F)$ and $q^2 + Fpq$; when $0 \le p \le 1$ and $F$ is a biological inbreeding
coefficient, these are the genotype frequencies of a biallelic locus. The weighted mean of genotype
values is affine in $F$, with slope $-pq(2w_{Aa} - w_{AA} - w_{aa})$ (`meanFitness_inbreeding`).

Source: [J. Felsenstein, *Theoretical Evolutionary Genetics* (Section V.14, equation (V-48),
p. 244)][felsenstein2019teg].
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.InbreedingMeanFitness

/-- **Mean fitness is affine in the inbreeding coefficient.** Let $p$ and $F$ be real numbers,
$q = 1 - p$, and give the genotypes $AA$, $Aa$, $aa$ the formal weights $p^2 + Fpq$, $2pq(1 - F)$
and $q^2 + Fpq$; when $0 \le p \le 1$ and $F$ is a biological inbreeding coefficient, they are the
genotype frequencies at a biallelic locus with allele frequency $p$. For real genotype values
$w_{AA}$, $w_{Aa}$, $w_{aa}$ let
$\bar w(F) = (p^2 + Fpq)\,w_{AA} + 2pq(1 - F)\,w_{Aa} + (q^2 + Fpq)\,w_{aa}$. Then:

1. for all real $F$, $\bar w(F) = \bar w(0) - F\,pq\,(2w_{Aa} - w_{AA} - w_{aa})$, so $\bar w$ is
   affine in $F$;
2. if $0 < p < 1$ and $F > 0$, then $\bar w(F) < \bar w(0)$ if and only if
   $w_{Aa} > (w_{AA} + w_{aa})/2$;
3. with genotypic values $a$, $d$, $-a$, $\bar w(0) - \bar w(F) = 2pqdF$ for all real $F$, $a$, $d$;
4. with fitnesses $1$, $1 - hs$, $1 - s$, $\bar w(F) = \bar w(0) - F\,pq\,s(1 - 2h)$ for all real
   $F$, $h$, $s$; and if $0 < p < 1$, $F > 0$ and $s > 0$, then $\bar w(F) < \bar w(0)$ if and only
   if $h < 1/2$.

The identities need none of the inequalities.

Source: [J. Felsenstein, *Theoretical Evolutionary Genetics* (Section V.14, equation (V-48),
p. 244)][felsenstein2019teg], for items 1 and 2; items 3 and 4 are derived here from (V-48) by
substituting their genotype values. -/
public theorem meanFitness_inbreeding (p : ℝ) :
    let w : ℝ → ℝ → ℝ → ℝ → ℝ := fun F wAA wAa waa =>
      (p ^ 2 + F * p * (1 - p)) * wAA + 2 * p * (1 - p) * (1 - F) * wAa +
        ((1 - p) ^ 2 + F * p * (1 - p)) * waa
    (∀ F wAA wAa waa : ℝ,
      w F wAA wAa waa = w 0 wAA wAa waa - F * p * (1 - p) * (2 * wAa - wAA - waa)) ∧
    (∀ F wAA wAa waa : ℝ, 0 < p → p < 1 → 0 < F →
      (w F wAA wAa waa < w 0 wAA wAa waa ↔ (wAA + waa) / 2 < wAa)) ∧
    (∀ F a d : ℝ, w 0 a d (-a) - w F a d (-a) = 2 * p * (1 - p) * d * F) ∧
    (∀ F h s : ℝ,
      w F 1 (1 - h * s) (1 - s) = w 0 1 (1 - h * s) (1 - s) - F * p * (1 - p) * s * (1 - 2 * h) ∧
      (0 < p → p < 1 → 0 < F → 0 < s →
        (w F 1 (1 - h * s) (1 - s) < w 0 1 (1 - h * s) (1 - s) ↔ h < 1 / 2))) := by
  intro w
  have hlin : ∀ F wAA wAa waa : ℝ,
      w F wAA wAa waa = w 0 wAA wAa waa - F * p * (1 - p) * (2 * wAa - wAA - waa) := by
    intro F wAA wAa waa
    simp only [w]
    ring
  refine ⟨hlin, ?_, ?_, ?_⟩
  · intro F wAA wAa waa hp0 hp1 hF
    have hk : 0 < F * p * (1 - p) := by
      have : 0 < 1 - p := by linarith
      positivity
    rw [hlin F wAA wAa waa]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · intro F a d
    rw [hlin F a d (-a)]
    ring
  · intro F h s
    refine ⟨by rw [hlin]; ring, fun hp0 hp1 hF hs => ?_⟩
    have hk : 0 < F * p * (1 - p) * s := by
      have : 0 < 1 - p := by linarith
      positivity
    rw [hlin F 1 (1 - h * s) (1 - s)]
    constructor
    · intro hlt
      nlinarith
    · intro hlt
      nlinarith

end Domains.Biology.PopulationGenetics.InbreedingMeanFitness
