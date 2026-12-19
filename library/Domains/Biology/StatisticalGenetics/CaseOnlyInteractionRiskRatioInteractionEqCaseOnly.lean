/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.CaseOnlyInteraction
import Mathlib.Tactic.FieldSimp

/-!
# Case-only odds ratio under population independence

For binary genotype $G$, exposure $E$ and disease $D$, the positive case and non-case cell
masses are $(a,b)$, $(c,d)$, $(e,f)$ and $(g,h)$ in strata $(G,E) = (0,0), (1,0), (0,1), (1,1)$,
respectively. If $G$ and $E$ are independent in the population,
$(g+h)(a+b) = (c+d)(e+f)$, the multiplicative risk-ratio interaction `SRR` equals the
case-only odds ratio $ag/(ce)$, computed from cases alone. Counts and normalized masses give
the same ratios, so no normalization hypothesis is needed.

This module proves `riskRatioInteraction_eq_caseOnly`.

## References

* Tyler J. VanderWeele, Sonia Hernández-Díaz and Miguel A. Hernán,
  *Case-only gene-environment interaction studies: when does association imply mechanistic
  interaction?*, Genetic Epidemiology 34 (2010), 327–334, Table 1 and Background, crediting
  Yang et al. (1999) and Schmidt and Schaid (1999).
  <https://pmc.ncbi.nlm.nih.gov/articles/PMC3112477/>
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.CaseOnlyInteractionRiskRatioInteractionEqCaseOnly
open WantedExt.Biology.StatisticalGenetics.CaseOnlyInteractionWanted

/-- **Case-only odds ratio under population independence** (VanderWeele et al. 2010,
Background). Let the eight cell masses `a, b, c, d, e, f, g, h` be positive. If `G` and `E` are
independent in the population, `(g + h)(a + b) = (c + d)(e + f)`, then `SRR = a g / (c e)`.

Source: VanderWeele et al. (2010), Background, crediting Yang et al. (1999) and Schmidt and
Schaid (1999). -/
public theorem riskRatioInteraction_eq_caseOnly {a b c d e f g h : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hind : (g + h) * (a + b) = (c + d) * (e + f)) :
    riskRatioInteraction a b c d e f g h = caseOnlyOddsRatio a c e g := by
  unfold riskRatioInteraction caseOnlyOddsRatio
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  have hcd : c + d ≠ 0 := ne_of_gt (add_pos hc hd)
  have hef : e + f ≠ 0 := ne_of_gt (add_pos he hf)
  have hgh : g + h ≠ 0 := ne_of_gt (add_pos hg hh)
  calc
    _ = a * g / (c * e) * ((c + d) * (e + f) / ((g + h) * (a + b))) := by field_simp
    _ = _ := by rw [hind, div_self (mul_ne_zero hcd hef), mul_one]

end Domains.Biology.StatisticalGenetics.CaseOnlyInteractionRiskRatioInteractionEqCaseOnly
