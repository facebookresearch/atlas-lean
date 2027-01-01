/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.CohenKappa
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Kappa for two categories from prevalence-adjusted agreement, prevalence and bias

Two raters classify the same items into two categories, with a $2 \times 2$ joint probability table
with rows $(a, b)$ and $(c, d)$. The prevalence-adjusted bias-adjusted kappa is
$\mathrm{PABAK} = 2p_o - 1$, with $p_o = a + d$ the observed agreement; the prevalence index is
$\mathrm{PI} = a - d$ and the bias index $\mathrm{BI} = b - c$. For a $2 \times 2$ joint probability
table, the chance agreement is $p_e = (1 + \mathrm{PI}^2 - \mathrm{BI}^2)/2$, and when $p_e < 1$
Cohen's kappa is
$(\mathrm{PABAK} - \mathrm{PI}^2 + \mathrm{BI}^2)/(1 - \mathrm{PI}^2 + \mathrm{BI}^2)$. Hence, when
moreover $p_o < 1$, kappa is at most PABAK exactly when $|\mathrm{BI}| \le |\mathrm{PI}|$, and equal
to it exactly when $|\mathrm{BI}| = |\mathrm{PI}|$.

**Setting.** Tables, the observed and chance agreements and Cohen's kappa are those of
`CohenKappa`, on two categories numbered $0$ and $1$. The statements use only that the entries add
up to $1$, which every joint probability table satisfies.

* `pabak`, `prevalenceIndex`, `biasIndex`: the prevalence-adjusted agreement and the two indices.
* `chance_eq_of_two`, `kappa_eq_of_two`: the chance agreement and kappa in terms of these three
  numbers.
* `kappa_le_pabak_iff`, `kappa_eq_pabak_iff`: the comparison of kappa with PABAK.

**Reading.** For $p_o < 1$ and $p_e < 1$, kappa lies below the prevalence-adjusted agreement exactly
when the prevalence index exceeds the bias index in absolute value, and above it exactly when the
bias index is the larger (tests).

## References

* T. Byrt, J. Bishop and J. B. Carlin, *Bias, prevalence and kappa*, Journal of Clinical
  Epidemiology 46 (1993), in substance.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.CohenKappaWanted

/-- The **prevalence-adjusted bias-adjusted kappa** $\mathrm{PABAK} = 2p_o - 1$ of a $2 \times 2$
array, with $p_o$ its observed agreement.

Source: T. Byrt, J. Bishop and J. B. Carlin, *Bias, prevalence and kappa*, Journal of Clinical
Epidemiology 46 (1993), in substance. Introduced here, as notation: this definition. -/
noncomputable def pabak (P : Fin 2 → Fin 2 → ℝ) : ℝ := 2 * observed P - 1

/-- The **prevalence index** $\mathrm{PI} = P(0, 0) - P(1, 1)$ of a $2 \times 2$ array.

Source: T. Byrt, J. Bishop and J. B. Carlin, *Bias, prevalence and kappa*, Journal of Clinical
Epidemiology 46 (1993), in substance. Introduced here, as notation: this definition. -/
def prevalenceIndex (P : Fin 2 → Fin 2 → ℝ) : ℝ := P 0 0 - P 1 1

/-- The **bias index** $\mathrm{BI} = P(0, 1) - P(1, 0)$ of a $2 \times 2$ array.

Source: T. Byrt, J. Bishop and J. B. Carlin, *Bias, prevalence and kappa*, Journal of Clinical
Epidemiology 46 (1993), in substance. Introduced here, as notation: this definition. -/
def biasIndex (P : Fin 2 → Fin 2 → ℝ) : ℝ := P 0 1 - P 1 0

variable {P : Fin 2 → Fin 2 → ℝ}

-- The total of a 2 × 2 array.
private theorem total_eq : ∑ t, ∑ j, P t j = P 0 0 + P 0 1 + P 1 0 + P 1 1 := by
  simp only [Fin.sum_univ_two]; ring

/-- **For a $2 \times 2$ joint probability table, the chance agreement is
$p_e = (1 + \mathrm{PI}^2 - \mathrm{BI}^2)/2$.** The statement needs only that the entries add up to
$1$.

Source: derived here. -/
theorem chance_eq_of_two (h1 : ∑ t, ∑ j, P t j = 1) :
    chance P = (1 + prevalenceIndex P ^ 2 - biasIndex P ^ 2) / 2 := by
  rw [total_eq] at h1
  simp only [chance, rowMargin, colMargin, prevalenceIndex, biasIndex, Fin.sum_univ_two]
  have : P 1 1 = 1 - P 0 0 - P 0 1 - P 1 0 := by linarith
  rw [this]
  ring

/-- **For a $2 \times 2$ joint probability table with chance agreement $p_e < 1$, Cohen's kappa is
$(\mathrm{PABAK} - \mathrm{PI}^2 + \mathrm{BI}^2)/(1 - \mathrm{PI}^2 + \mathrm{BI}^2)$.** The
denominator is $2(1 - p_e)$.

Source: T. Byrt, J. Bishop and J. B. Carlin, *Bias, prevalence and kappa*, Journal of Clinical
Epidemiology 46 (1993), in substance. Derived here: this statement. -/
theorem kappa_eq_of_two (h1 : ∑ t, ∑ j, P t j = 1) (he : chance P < 1) :
    kappa P = (pabak P - prevalenceIndex P ^ 2 + biasIndex P ^ 2) /
      (1 - prevalenceIndex P ^ 2 + biasIndex P ^ 2) := by
  have hc := chance_eq_of_two h1
  have hD : 1 - prevalenceIndex P ^ 2 + biasIndex P ^ 2 = 2 * (1 - chance P) := by
    rw [hc]; ring
  rw [kappa, hD, pabak]
  have : 1 - chance P ≠ 0 := by linarith
  rw [show 2 * observed P - 1 - prevalenceIndex P ^ 2 + biasIndex P ^ 2 =
    2 * (observed P - chance P) by rw [hc]; ring]
  field_simp

-- `κ - PABAK` in terms of the two indices.
private theorem kappa_sub_pabak (h1 : ∑ t, ∑ j, P t j = 1) (he : chance P < 1) :
    kappa P - pabak P = (biasIndex P ^ 2 - prevalenceIndex P ^ 2) *
      ((1 - pabak P) / (1 - prevalenceIndex P ^ 2 + biasIndex P ^ 2)) := by
  have hD : 1 - prevalenceIndex P ^ 2 + biasIndex P ^ 2 ≠ 0 := by
    have := chance_eq_of_two h1; nlinarith
  rw [kappa_eq_of_two h1 he]
  field_simp
  ring

-- The factor of `κ - PABAK` beside the indices is positive.
private theorem factor_pos (h1 : ∑ t, ∑ j, P t j = 1) (ho : observed P < 1)
    (he : chance P < 1) :
    0 < (1 - pabak P) / (1 - prevalenceIndex P ^ 2 + biasIndex P ^ 2) := by
  have := chance_eq_of_two h1
  apply div_pos
  · rw [pabak]; linarith
  · nlinarith

/-- **For a $2 \times 2$ joint probability table with $p_o < 1$ and $p_e < 1$, Cohen's kappa is at
most PABAK exactly when $|\mathrm{BI}| \le |\mathrm{PI}|$.**

Source: derived here. -/
theorem kappa_le_pabak_iff (h1 : ∑ t, ∑ j, P t j = 1) (ho : observed P < 1)
    (he : chance P < 1) : kappa P ≤ pabak P ↔ |biasIndex P| ≤ |prevalenceIndex P| := by
  have h := kappa_sub_pabak h1 he
  have hpos := factor_pos h1 ho he
  rw [← sub_nonpos, h, ← sq_le_sq]
  constructor
  · intro hle
    by_contra hgt
    have : 0 < biasIndex P ^ 2 - prevalenceIndex P ^ 2 := by linarith [lt_of_not_ge hgt]
    linarith [mul_pos this hpos]
  · intro hle
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le

/-- **For a $2 \times 2$ joint probability table with $p_o < 1$ and $p_e < 1$, Cohen's kappa equals
PABAK exactly when $|\mathrm{BI}| = |\mathrm{PI}|$.**

Source: derived here. -/
theorem kappa_eq_pabak_iff (h1 : ∑ t, ∑ j, P t j = 1) (ho : observed P < 1)
    (he : chance P < 1) : kappa P = pabak P ↔ |biasIndex P| = |prevalenceIndex P| := by
  have h := kappa_sub_pabak h1 he
  have hpos := factor_pos h1 ho he
  rw [← sub_eq_zero, h, mul_eq_zero, or_iff_left hpos.ne', sub_eq_zero,
    ← sq_eq_sq_iff_abs_eq_abs]

end WantedExt.Biology.StatisticalGenetics.CohenKappaWanted
