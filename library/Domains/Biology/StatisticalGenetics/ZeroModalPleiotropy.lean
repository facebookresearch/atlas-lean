/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Zero modal pleiotropy assumption

`WantedExt.Biology.StatisticalGenetics.ZeroModalPleiotropyWanted.pleiotropyBias`
defines horizontal pleiotropic bias.
`WantedExt.Biology.StatisticalGenetics.ZeroModalPleiotropyWanted.IsMode` and
`WantedExt.Biology.StatisticalGenetics.ZeroModalPleiotropyWanted.IsWeightedMode`
compare the size and total weight of each value group strictly.
`WantedExt.Biology.StatisticalGenetics.ZeroModalPleiotropyWanted.ZEMPA` and
`WantedExt.Biology.StatisticalGenetics.ZeroModalPleiotropyWanted.WeightedZEMPA`
require zero to be the respective mode of the biases.

## Main results

`WantedExt.Biology.StatisticalGenetics.ZeroModalPleiotropyWanted.isMode_ratioEstimate_of_zempa`
identifies the causal effect as the unweighted or weighted mode of the ratio
estimands under ZEMPA (respectively weighted ZEMPA), assuming a finite, nonempty
set of variants, nonzero exposure associations, and outcome associations equal to
the causal effect times exposure plus pleiotropy.
Weights may be any real numbers. The proof translates each bias group by the causal effect.

Sources: F. P. Hartwig, G. Davey Smith, J. Bowden, "Robust inference in summary
data Mendelian randomization via the zero modal pleiotropy assumption",
Int. J. Epidemiol. 46 (2017), 1985–1998,
https://doi.org/10.1093/ije/dyx102 (PMC5837715). Methods, Equations (1)–(7).
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.ZeroModalPleiotropyWanted

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate)

/-- The horizontal pleiotropic bias `b_j = α_j / βX_j` of variant `j`. With
`βX_j ≠ 0` and `βY_j = β * βX_j + α_j`, the ratio estimand is `β + b_j`.
Hartwig, Davey Smith and Bowden (2017) define `b_j` for `βX_j ≠ 0`; here `b_j = 0`
when `βX_j = 0`. -/
noncomputable def pleiotropyBias {ι : Type*} (βX α : ι → ℝ) (j : ι) : ℝ :=
  α j / βX j

/-- `m` is the (unweighted) mode of `f`: strictly more variants take the value
`m` than take any other single value. -/
def IsMode {ι : Type*} [Fintype ι] (f : ι → ℝ) (m : ℝ) : Prop :=
  ∀ v, v ≠ m → (Finset.univ.filter (fun j => f j = v)).card <
    (Finset.univ.filter (fun j => f j = m)).card

/-- `m` is the weighted mode of `f`: the total weight of the variants with value
`m` strictly exceeds that of the variants with any other single value. -/
def IsWeightedMode {ι : Type*} [Fintype ι] (w f : ι → ℝ) (m : ℝ) : Prop :=
  ∀ v, v ≠ m → ∑ j ∈ Finset.univ.filter (fun j => f j = v), w j <
    ∑ j ∈ Finset.univ.filter (fun j => f j = m), w j

/-- The ZEro Modal Pleiotropy Assumption (ZEMPA): the most frequent bias is `0`,
i.e. the valid group is strictly larger than every group sharing a nonzero
bias (`n_0 > max (n_1, …, n_k)`). -/
def ZEMPA {ι : Type*} [Fintype ι] (b : ι → ℝ) : Prop :=
  IsMode b 0

/-- The weighted ZEMPA: the total weight of the valid variants strictly exceeds
the total weight of every group sharing a nonzero bias. Every nonzero value is
compared, a value that no variant takes counting as a group of total weight `0`, so
the valid variants' total weight is also positive. Hartwig, Davey Smith and Bowden
(2017) state it for positive weights (the standardized inverse-variance weights of
their Equation (5), or `1 / L`) as `w_0 > max (w_1, …, w_k)`. -/
def WeightedZEMPA {ι : Type*} [Fintype ι] (w b : ι → ℝ) : Prop :=
  IsWeightedMode w b 0

/-- **Zero modal pleiotropy identification** (Hartwig, Davey Smith and Bowden
2017, Methods, Equations (1)–(7)): with `βX_j ≠ 0` and
`βY_j = β * βX_j + α_j`, so each ratio estimand is `β + b_j`, ZEMPA implies the
(unweighted) mode of the ratio estimands is the causal effect `β`, and weighted
ZEMPA implies the weighted mode is `β`. Finiteness is `Fintype ι`; nonemptiness
(`Nonempty ι`, i.e. `L ≥ 1`) is the source's implicit condition. The source's
weights (inverse-variance or `1 / L`) are positive, but the identification holds
for any real weights.

Source: Hartwig, Davey Smith and Bowden (2017), Methods, Equations (1)–(7). -/
public theorem isMode_ratioEstimate_of_zempa {ι : Type*} [Fintype ι] [Nonempty ι]
    (βX βY α : ι → ℝ) (β : ℝ) (w : ι → ℝ)
    (hX : ∀ j, βX j ≠ 0)
    (hY : ∀ j, βY j = β * βX j + α j) :
    (ZEMPA (pleiotropyBias βX α) → IsMode (ratioEstimate βX βY) β) ∧
      (WeightedZEMPA w (pleiotropyBias βX α) →
        IsWeightedMode w (ratioEstimate βX βY) β)
    := by
  classical
  have hratio (j : ι) : ratioEstimate βX βY j = β + pleiotropyBias βX α j := by
    simp only [ratioEstimate, pleiotropyBias, hY j, add_div, mul_div_assoc,
      div_self (hX j), mul_one]
  have hfilter (v : ℝ) :
      Finset.univ.filter (fun j => ratioEstimate βX βY j = v) =
        Finset.univ.filter (fun j => pleiotropyBias βX α j = v - β) := by
    apply Finset.filter_congr
    intro j _
    rw [hratio]
    simp only [eq_sub_iff_add_eq, add_comm β]
  have hzero :
      Finset.univ.filter (fun j => ratioEstimate βX βY j = β) =
        Finset.univ.filter (fun j => pleiotropyBias βX α j = 0) := by
    simpa only [sub_self] using hfilter β
  constructor
  · intro hz v hv
    rw [hfilter v, hzero]
    exact hz (v - β) (sub_ne_zero.mpr hv)
  · intro hz v hv
    rw [hfilter v, hzero]
    exact hz (v - β) (sub_ne_zero.mpr hv)

end WantedExt.Biology.StatisticalGenetics.ZeroModalPleiotropyWanted
