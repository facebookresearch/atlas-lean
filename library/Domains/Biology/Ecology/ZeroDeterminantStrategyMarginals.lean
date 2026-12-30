/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marginals of the memory-one outcome matrix

For simultaneous play in outcome order `CC, CD, DC, DD`, the Press–Dyson matrix is
row-stochastic when both memory-one vectors have entries in `[0, 1]`. Summing the
columns in which a player cooperates gives that player's one-step marginal.

For payoffs with `T > R > P` (any `S`), if a feasible memory-one strategy
has adjusted column `α S_X + γ 1`, then `α = 0` and the strategy is `(1, 1, 0, 0)`.

## References

* William H. Press and Freeman J. Dyson, "Iterated Prisoner’s Dilemma contains strategies that
  dominate any evolutionary opponent", Proc. Natl. Acad. Sci. USA 109 (2012), 10409–10413,
  equation (1), and equation (10) with the feasibility conclusion that follows it (p. 10411).
  https://doi.org/10.1073/pnas.1206569109
-/

public section

namespace Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals

open Matrix WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet

/-- **The memory-one outcome matrix is row-stochastic.** If every entry of both real
memory-one strategy vectors `p` and `q` lies in `[0, 1]`, then `markovMatrix p q` has
nonnegative entries and each of its four rows sums to `1`. -/
theorem markovMatrix_mem_rowStochastic_of_mem_Icc {p q : Fin 4 → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
    markovMatrix p q ∈ rowStochastic ℝ (Fin 4) := by
  refine mem_rowStochastic_iff_sum.mpr ⟨?_, ?_⟩
  · intro i j
    have hy : ![q 0, q 2, q 1, q 3] i ∈ Set.Icc (0 : ℝ) 1 := by
      fin_cases i <;> simpa using hq _
    rw [markovMatrix_apply]
    apply mul_nonneg
    · split
      · exact (hp i).1
      · exact sub_nonneg.mpr (hp i).2
    · split
      · exact hy.1
      · exact sub_nonneg.mpr hy.2
  · intro i
    norm_num [Fin.sum_univ_four, markovMatrix_apply]
    ring

/-- **One-step cooperation marginals.** For real vectors `p`, `q` and row weights `v`, the
sum of columns `CC, CD` of `v ᵥ* markovMatrix p q` is `v ⬝ᵥ p`, and the sum of columns
`CC, DC` is `v ⬝ᵥ ![q 0, q 2, q 1, q 3]`, with player 2's vector reindexed to player 1's
outcome order. These identities do not require nonnegative or normalized weights. -/
theorem vecMul_markovMatrix_marginals (p q v : Fin 4 → ℝ) :
    (v ᵥ* markovMatrix p q) 0 + (v ᵥ* markovMatrix p q) 1 = v ⬝ᵥ p ∧
    (v ᵥ* markovMatrix p q) 0 + (v ᵥ* markovMatrix p q) 2 = v ⬝ᵥ ![q 0, q 2, q 1, q 3] := by
  constructor <;> norm_num [vecMul, dotProduct, Fin.sum_univ_four, markovMatrix_apply] <;> ring

end Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals

namespace WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

/-- X's stage payoffs `S_X = (R, S, T, P)` over `cc, cd, dc, dd`. -/
@[expose] def payoffX (R S T P : ℝ) : Fin 4 → ℝ :=
  ![R, S, T, P]

end WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

namespace Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals

open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet

/-- **X's payoff after mutual cooperation.** The `CC` coordinate of X's payoff vector is `R`. -/
theorem payoffX_apply_zero (R S T P : ℝ) : payoffX R S T P 0 = R := rfl

/- X receives S when X cooperates and Y defects. -/
theorem payoffX_apply_one (R S T P : ℝ) : payoffX R S T P 1 = S := rfl

/-- **X's payoff after unilateral defection.** The `DC` coordinate of X's payoff vector is `T`. -/
theorem payoffX_apply_two (R S T P : ℝ) : payoffX R S T P 2 = T := rfl

/-- **X's payoff after mutual defection.** The `DD` coordinate of X's payoff vector is `P`. -/
theorem payoffX_apply_three (R S T P : ℝ) : payoffX R S T P 3 = P := rfl

/-- **X cannot fix her own score** (Press and Dyson 2012, eq. (10)). If `T > R > P` (for any real
`S`; no `S < P` ordering is needed) and a memory-one strategy `p` satisfies `p̃ = α S_X + γ 1` for
reals `α, γ`, then `α = 0` and `p` is the singular strategy `(1, 1, 0, 0)`.

Source: Press and Dyson (2012), "X tries to set her own score", eq. (10). -/
theorem own_score_singular {R S T P α γ : ℝ} (hTR : R < T) (hRP : P < R)
    {p : Fin 4 → ℝ} (hp : IsStrategy p)
    (hzd : pTilde p = fun i => α * payoffX R S T P i + γ) :
    α = 0 ∧ p = ![1, 1, 0, 0] := by
  obtain ⟨hp_nonneg, hp_le_one⟩ := isStrategy_iff_bounds.mp hp
  have hcc : -1 + p 0 = α * R + γ := by
    simpa only [pTilde_apply_of_lt_two p 0 (by decide), payoffX_apply_zero] using
      congrFun hzd (0 : Fin 4)
  have hdc : p 2 = α * T + γ := by
    simpa only [pTilde_apply_of_two_le p 2 (by decide), payoffX_apply_two] using
      congrFun hzd (2 : Fin 4)
  have hdd : p 3 = α * P + γ := by
    simpa only [pTilde_apply_of_two_le p 3 (by decide), payoffX_apply_three] using
      congrFun hzd (3 : Fin 4)
  have hcc_nonpos : α * R + γ ≤ 0 := by
    rw [← hcc]
    linarith only [hp_le_one 0]
  have hdc_nonneg : 0 ≤ α * T + γ := hdc ▸ hp_nonneg 2
  have hdd_nonneg : 0 ≤ α * P + γ := hdd ▸ hp_nonneg 3
  have hα_nonneg : 0 ≤ α := by
    by_contra! hα
    have hprod := mul_pos_of_neg_of_neg hα (sub_neg.mpr hTR)
    linarith only [hcc_nonpos, hdc_nonneg, hprod]
  have hα_nonpos : α ≤ 0 := by
    by_contra! hα
    have hprod := mul_pos hα (sub_pos.mpr hRP)
    linarith only [hcc_nonpos, hdd_nonneg, hprod]
  have hα := le_antisymm hα_nonpos hα_nonneg
  have hγ : γ = 0 := le_antisymm
    (by simpa [hα] using hcc_nonpos) (by simpa [hα] using hdc_nonneg)
  have hzero (i : Fin 4) : pTilde p i = 0 := by
    simp only [hzd, hα, zero_mul, hγ, add_zero]
  refine ⟨hα, funext fun i => ?_⟩
  fin_cases i
  · have hi := (pTilde_apply_of_lt_two p 0 (by decide)).symm.trans (hzero 0)
    change p 0 = 1
    linarith only [hi]
  · have hi := (pTilde_apply_of_lt_two p 1 (by decide)).symm.trans (hzero 1)
    change p 1 = 1
    linarith only [hi]
  · exact (pTilde_apply_of_two_le p 2 (by decide)).symm.trans (hzero 2)
  · exact (pTilde_apply_of_two_le p 3 (by decide)).symm.trans (hzero 3)

end Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
