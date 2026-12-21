/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Case-only odds ratios and multiplicative interaction

For binary genotype $G$, exposure $E$ and disease $D$, the positive case and non-case cell
masses are $(a,b)$, $(c,d)$, $(e,f)$ and $(g,h)$ in strata $(G,E) = (0,0), (1,0), (0,1), (1,1)$,
respectively. If $G$ and $E$ are independent among non-cases, equivalently $bh = df$, the
multiplicative odds-ratio interaction equals the case-only odds ratio $ag/(ce)$. The identity
uses neither population independence nor a rare-disease approximation. Counts and normalized
masses give the same ratios, so no normalization hypothesis is needed.

A second result gives a positive table with dependence among non-cases and in the population,
with both multiplicative interactions equal to $1$ but the case-only odds ratio different from $1$.

A third result is the rare-disease limit. Let $G$ and $E$ be independent in the population, with
$P(G = 1) = \pi_G$ and $P(E = 1) = \pi_E$ in $(0, 1)$, and let the disease risk in stratum
$(G, E) = (i, j)$ be $\varepsilon \rho_{ij}$ with $\rho_{00} = 1$. Then the odds-ratio interaction
tends to $\rho_{11}/(\rho_{10}\rho_{01})$ as $\varepsilon \to 0^+$. As a limit of the eight cell
formulas it needs only $\rho_{10} \ne 0$ and $\rho_{01} \ne 0$: $\rho_{10}$, $\rho_{01}$ and
$\rho_{11}$ need not be positive.

## References

* Tyler J. VanderWeele, Sonia Hernández-Díaz and Miguel A. Hernán,
  *Case-only gene-environment interaction studies: when does association imply mechanistic
  interaction?*, Genetic Epidemiology 34 (2010), 327–334, Table 1 and Appendix A
  (Independence Assumption of the Case-Only Study).
  <https://pmc.ncbi.nlm.nih.gov/articles/PMC3112477/>
* Walter W. Piegorsch, Clarice R. Weinberg and Jack A. Taylor,
  *Non-hierarchical logistic models and case-only designs for assessing susceptibility in
  population-based case-control studies*, Statistics in Medicine 13 (1994), 153–162,
  the odds-ratio derivation credited in Appendix A of the preceding paper.
  <https://pubmed.ncbi.nlm.nih.gov/8122051/>
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.CaseOnlyInteractionWanted

/-- The risk-ratio interaction `SRR = RR_ge / (RR_g RR_e)` for cell masses `a, …, h` (cases and
non-cases at `(G, E) = (0, 0), (1, 0), (0, 1), (1, 1)`), where each relative risk compares the risk
in a cell with the risk `a / (a + b)` in the doubly unexposed cell. It is meaningful for positive
cell masses; if any denominator is `0`, Lean's convention `x / 0 = 0` applies. -/
noncomputable def riskRatioInteraction (a b c d e f g h : ℝ) : ℝ :=
  (g / (g + h) / (a / (a + b))) /
    ((c / (c + d) / (a / (a + b))) * (e / (e + f) / (a / (a + b))))

/-- The odds-ratio interaction `SOR = OR_ge / (OR_g OR_e)`, with `OR_g = b c / (a d)`,
`OR_e = b e / (a f)` and `OR_ge = b g / (a h)`. It is meaningful for positive cell masses; if any
denominator is `0`, Lean's convention `x / 0 = 0` applies. -/
noncomputable def oddsRatioInteraction (a b c d e f g h : ℝ) : ℝ :=
  (b * g / (a * h)) / ((b * c / (a * d)) * (b * e / (a * f)))

/-- The case-only odds ratio `a g / (c e)` between genotype and exposure among the cases. It is
meaningful when `c e ≠ 0`; if `c e = 0`, Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def caseOnlyOddsRatio (a c e g : ℝ) : ℝ :=
  a * g / (c * e)

/-- **Case-only odds ratio under non-case independence** (Piegorsch, Weinberg and Taylor 1994;
VanderWeele et al. 2010, Appendix A). Let the eight cell masses `a, b, c, d, e, f, g, h` be
positive. If `G` and `E` are independent among the non-cases, `b h = d f`, then
`SOR = a g / (c e)`.

Source: VanderWeele et al. (2010), Appendix A, crediting Piegorsch et al. (1994). -/
theorem oddsRatioInteraction_eq_caseOnly {a b c d e f g h : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hind : b * h = d * f) :
    oddsRatioInteraction a b c d e f g h = caseOnlyOddsRatio a c e g := by
  unfold oddsRatioInteraction caseOnlyOddsRatio
  calc
    _ = a * g / (c * e) * (d * f / (b * h)) := by field_simp
    _ = _ := by rw [← hind, div_self (mul_ne_zero hb.ne' hh.ne'), mul_one]

/-- **Under dependence, the case-only odds ratio can differ from `1` without interaction.** There
are positive cell masses `a, b, c, d, e, f, g, h` with no multiplicative interaction on either
scale, `SRR = 1` and `SOR = 1`, whose case-only odds ratio `a g / (c e)` is not `1`; in such a law
`G` and `E` are dependent (VanderWeele et al. 2010). This is a counterexample: it exhibits one
such law, not a failure in every law where `G` and `E` are dependent.

Source: VanderWeele et al. (2010), on the sensitivity of the design to the independence
assumption; the example is derived. -/
theorem exists_caseOnly_ne_one :
    ∃ a b c d e f g h : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧ 0 < g ∧ 0 < h ∧
      riskRatioInteraction a b c d e f g h = 1 ∧ oddsRatioInteraction a b c d e f g h = 1 ∧
      caseOnlyOddsRatio a c e g ≠ 1 := by
  -- In each stratum the case and non-case masses are equal, so its risk is `1/2` and odds are `1`.
  refine ⟨1 / 6, 1 / 6, 1 / 12, 1 / 12, 1 / 12, 1 / 12, 1 / 6, 1 / 6, ?_⟩
  norm_num [riskRatioInteraction, oddsRatioInteraction, caseOnlyOddsRatio]

open Filter Topology

-- For `ε ≠ 0` and nonzero factors, the odds-ratio interaction of the rare-disease table is an
-- explicit rational function of `ε`.
private theorem oddsRatioInteraction_rare_eq {πG πE ρ10 ρ01 ρ11 ε : ℝ}
    (hG0 : πG ≠ 0) (hG1 : 1 - πG ≠ 0) (hE0 : πE ≠ 0) (hE1 : 1 - πE ≠ 0) (h10 : ρ10 ≠ 0)
    (h01 : ρ01 ≠ 0) (hε : ε ≠ 0) (h1 : 1 - ε ≠ 0) (h2 : 1 - ε * ρ10 ≠ 0)
    (h3 : 1 - ε * ρ01 ≠ 0) (h4 : 1 - ε * ρ11 ≠ 0) :
    oddsRatioInteraction
        (ε * ((1 - πG) * (1 - πE))) ((1 - ε) * ((1 - πG) * (1 - πE)))
        (ε * ρ10 * (πG * (1 - πE))) ((1 - ε * ρ10) * (πG * (1 - πE)))
        (ε * ρ01 * ((1 - πG) * πE)) ((1 - ε * ρ01) * ((1 - πG) * πE))
        (ε * ρ11 * (πG * πE)) ((1 - ε * ρ11) * (πG * πE)) =
      ρ11 * ((1 - ε * ρ10) * (1 - ε * ρ01)) / ((1 - ε) * (1 - ε * ρ11) * (ρ10 * ρ01)) := by
  unfold oddsRatioInteraction
  field_simp

/-- **Rare-disease limit of the odds-ratio interaction, with $\rho_{ij}$ of any sign.** Let $\pi_G$
and $\pi_E$ be real numbers in $(0, 1)$, let $\rho_{10}$ and $\rho_{01}$ be nonzero real numbers,
and let $\rho_{11}$ be any real number. For a real number $\varepsilon$, let
$a = \varepsilon (1 - \pi_G)(1 - \pi_E)$, $b = (1 - \varepsilon)(1 - \pi_G)(1 - \pi_E)$,
$c = \varepsilon \rho_{10} \pi_G (1 - \pi_E)$, $d = (1 - \varepsilon \rho_{10}) \pi_G (1 - \pi_E)$,
$e = \varepsilon \rho_{01} (1 - \pi_G) \pi_E$, $f = (1 - \varepsilon \rho_{01})(1 - \pi_G) \pi_E$,
$g = \varepsilon \rho_{11} \pi_G \pi_E$ and $h = (1 - \varepsilon \rho_{11}) \pi_G \pi_E$. Then the
odds-ratio interaction $\frac{bg/(ah)}{(bc/(ad))\,(be/(af))}$ of these eight numbers, with $x/0$
read as $0$, tends to $\rho_{11}/(\rho_{10} \rho_{01})$ as $\varepsilon \to 0^+$.

When $\rho_{10}$, $\rho_{01}$ and $\rho_{11}$ are positive and $0 < \varepsilon \le 1$ with
$\varepsilon \rho_{10}$, $\varepsilon \rho_{01}$ and $\varepsilon \rho_{11}$ at most $1$, the
numbers $a, c, e, g$ are the case masses and $b, d, f, h$ the non-case masses of the strata
$(G, E) = (0, 0), (1, 0), (0, 1), (1, 1)$, for a binary genotype $G$ and a binary exposure $E$,
independent with $P(G = 1) = \pi_G$ and $P(E = 1) = \pi_E$, and a binary disease whose risk in
stratum $(i, j)$ is $\varepsilon \rho_{ij}$, with $\rho_{00} = 1$.

Source: derived here, generalizing the rare-disease limit of the ATLAS roadmap page
*Rare-disease limit*, which states it for positive $\rho_{10}$, $\rho_{01}$ and $\rho_{11}$. -/
theorem tendsto_oddsRatioInteraction_rare_of_ne_zero {πG πE ρ10 ρ01 ρ11 : ℝ}
    (hG0 : 0 < πG) (hG1 : πG < 1) (hE0 : 0 < πE) (hE1 : πE < 1) (h10 : ρ10 ≠ 0)
    (h01 : ρ01 ≠ 0) :
    Tendsto (fun ε : ℝ => oddsRatioInteraction
        (ε * ((1 - πG) * (1 - πE))) ((1 - ε) * ((1 - πG) * (1 - πE)))
        (ε * ρ10 * (πG * (1 - πE))) ((1 - ε * ρ10) * (πG * (1 - πE)))
        (ε * ρ01 * ((1 - πG) * πE)) ((1 - ε * ρ01) * ((1 - πG) * πE))
        (ε * ρ11 * (πG * πE)) ((1 - ε * ρ11) * (πG * πE)))
      (𝓝[>] 0) (𝓝 (ρ11 / (ρ10 * ρ01))) := by
  have hlim : Tendsto (fun ε : ℝ =>
      ρ11 * ((1 - ε * ρ10) * (1 - ε * ρ01)) / ((1 - ε) * (1 - ε * ρ11) * (ρ10 * ρ01)))
      (𝓝[>] 0) (𝓝 (ρ11 / (ρ10 * ρ01))) := by
    have hnum : Continuous fun ε : ℝ => ρ11 * ((1 - ε * ρ10) * (1 - ε * ρ01)) := by fun_prop
    have hden : Continuous fun ε : ℝ => (1 - ε) * (1 - ε * ρ11) * (ρ10 * ρ01) := by fun_prop
    have h0 : (1 - 0) * (1 - 0 * ρ11) * (ρ10 * ρ01) ≠ 0 := by simpa using mul_ne_zero h10 h01
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h := (hnum.tendsto 0).div (hden.tendsto 0) h0
    rw [show ρ11 * ((1 - 0 * ρ10) * (1 - 0 * ρ01)) /
        ((1 - 0) * (1 - 0 * ρ11) * (ρ10 * ρ01)) = ρ11 / (ρ10 * ρ01) by simp] at h
    exact h
  refine hlim.congr' ?_
  have hev (r : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 - ε * r ≠ 0 := by
    have hc : Continuous fun ε : ℝ => 1 - ε * r := by fun_prop
    exact ((hc.tendsto 0).eventually_ne (by simp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hev 1, hev ρ10, hev ρ01, hev ρ11] with ε hε h1 h2 h3 h4
  rw [mul_one] at h1
  exact (oddsRatioInteraction_rare_eq hG0.ne' (sub_ne_zero.2 hG1.ne') hE0.ne'
    (sub_ne_zero.2 hE1.ne') h10 h01 (ne_of_gt hε) h1 h2 h3 h4).symm

-- The proof is `tendsto_oddsRatioInteraction_rare_of_ne_zero`, which needs no condition on `ρ11`
-- and only `ρ10 ≠ 0`, `ρ01 ≠ 0`; so `h11` is unused, and the statement keeps it from the page.
set_option linter.unusedVariables false in
/-- **Rare-disease limit** (VanderWeele et al. 2010). Let `G` and `E` be independent in the
population with `P(G = 1) = π_G ∈ (0, 1)` and `P(E = 1) = π_E ∈ (0, 1)`, and let the disease risk
in cell `(G, E) = (i, j)` be `ε ρ_{ij}` with `ρ_{00} = 1` and positive relative risks
`ρ_{10}, ρ_{01}, ρ_{11}`. Write the cell masses as risk times population frequency for cases and
`(1 - risk)` times frequency for non-cases. Then the odds-ratio interaction tends to
`ρ_{11} / (ρ_{10} ρ_{01})`, the risk-ratio interaction, as `ε → 0⁺`.

Source: VanderWeele et al. (2010), Background and Appendix A (the rare-disease approximation),
derived as a limit. -/
@[nolint unusedArguments]
theorem tendsto_oddsRatioInteraction_rare {πG πE ρ10 ρ01 ρ11 : ℝ}
    (hG0 : 0 < πG) (hG1 : πG < 1) (hE0 : 0 < πE) (hE1 : πE < 1) (h10 : 0 < ρ10) (h01 : 0 < ρ01)
    (h11 : 0 < ρ11) :
    Tendsto (fun ε : ℝ => oddsRatioInteraction
        (ε * ((1 - πG) * (1 - πE))) ((1 - ε) * ((1 - πG) * (1 - πE)))
        (ε * ρ10 * (πG * (1 - πE))) ((1 - ε * ρ10) * (πG * (1 - πE)))
        (ε * ρ01 * ((1 - πG) * πE)) ((1 - ε * ρ01) * ((1 - πG) * πE))
        (ε * ρ11 * (πG * πE)) ((1 - ε * ρ11) * (πG * πE)))
      (𝓝[>] 0) (𝓝 (ρ11 / (ρ10 * ρ01))) :=
  tendsto_oddsRatioInteraction_rare_of_ne_zero hG0 hG1 hE0 hE1 h10.ne' h01.ne'

end WantedExt.Biology.StatisticalGenetics.CaseOnlyInteractionWanted
