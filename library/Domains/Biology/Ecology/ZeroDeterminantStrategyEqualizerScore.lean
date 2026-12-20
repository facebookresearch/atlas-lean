/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
public import Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
public import Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals

/-!
# X sets Y's score: equalizer strategies

This module defines `payoffY` and proves `equalizer_score`: for `R ≠ P` and arbitrary real
four-vectors `p, q : Fin 4 → ℝ`, if `p` satisfies X's equalizer equations and
`(1 - p₁) + p₄ ≠ 0`, then `v · S_Y` is fixed for every vector `v` satisfying
`IsStationary (markovMatrix p q) v` (including when the matrix is singular); feasible memory-one
strategies (`IsStrategy`, entries in `[0, 1]`) yield the probabilistic game interpretation as a
special case. It uses `markovMatrix`, `IsStationary` and `IsStrategy` from
`Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet`.

If X's adjusted cooperation column is `α S_X + β S_Y + γ 1` for reals `α, β, γ` and
both players use feasible memory-one strategies, every stationary distribution gives scores
satisfying `α s_X + β s_Y + γ = 0`, even when the Press–Dyson denominator vanishes.

## References

* William H. Press and Freeman J. Dyson, "Iterated Prisoner's Dilemma contains strategies
  that dominate any evolutionary opponent", Proc. Natl. Acad. Sci. USA 109 (2012), 10409–10413,
  "Zero-Determinant Strategies", eq. (7), and "X Unilaterally Sets Y's Score", eqs. (8)–(9).
  https://doi.org/10.1073/pnas.1206569109
* The stationarity calculation uses `vecMul_markovMatrix_marginals` from
  `Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals`.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

open Matrix Set
open Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
open Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals

/-- Y's stage payoffs `S_Y = (R, T, S, P)` over `cc, cd, dc, dd` (seen from X). -/
def payoffY (R S T P : ℝ) : Fin 4 → ℝ :=
  ![R, T, S, P]

private theorem stationary_cooperation_change {p q v : Fin 4 → ℝ}
    (hv : IsStationary (markovMatrix p q) v) :
    v 0 * (-1 + p 0) + v 1 * (-1 + p 1) + v 2 * p 2 + v 3 * p 3 = 0 := by
  have h := (vecMul_markovMatrix_marginals p q v).1
  rw [(isStationary_iff.mp hv).1] at h
  simp only [dotProduct, Fin.sum_univ_four] at h
  linear_combination -h

end WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

namespace Domains.Biology.Ecology.ZeroDeterminantStrategyEqualizerScore

open Matrix Set WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

open Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet

/- Y's payoff vector, in X's outcome order. -/
theorem payoffY_eq_vec (R S T P : ℝ) : payoffY R S T P = ![R, T, S, P] := rfl

/-- **X sets Y's score: equalizer strategies** (Press and Dyson 2012, eqs. (8)–(9)). Let `R ≠ P`,
and let `p : Fin 4 → ℝ` be any real four-vector satisfying
`p₂ = (p₁ (T - P) - (1 + p₄)(T - R)) / (R - P)`,
`p₃ = ((1 - p₁)(P - S) + p₄ (R - S)) / (R - P)`, and `(1 - p₁) + p₄ ≠ 0`. Then for every real
four-vector `q : Fin 4 → ℝ` and every `v : Fin 4 → ℝ` satisfying
`IsStationary (markovMatrix p q) v`,
`v · S_Y = ((1 - p₁) P + p₄ R) / ((1 - p₁) + p₄)`. In particular, when `p` and `q` are feasible
memory-one strategies (entries in `[0, 1]`), X unilaterally sets Y's expected score. No
nondegeneracy assumption `D(p, q, 1) ≠ 0` is needed: every stationary `v` satisfies `v · p̃ = 0`,
since `p̃` is the sum of the first two columns of `M(p, q) - I`.

Source: Press and Dyson (2012), "X unilaterally sets Y's score", eqs. (8)–(9). -/
public theorem equalizer_score {R S T P : ℝ} (hRP : R ≠ P) {p : Fin 4 → ℝ}
    (hp2 : p 1 = (p 0 * (T - P) - (1 + p 3) * (T - R)) / (R - P))
    (hp3 : p 2 = ((1 - p 0) * (P - S) + p 3 * (R - S)) / (R - P))
    (hden : (1 - p 0) + p 3 ≠ 0) {q : Fin 4 → ℝ} {v : Fin 4 → ℝ}
    (hv : IsStationary (markovMatrix p q) v) :
    v ⬝ᵥ payoffY R S T P = ((1 - p 0) * P + p 3 * R) / ((1 - p 0) + p 3) := by
  have hD : R - P ≠ 0 := sub_ne_zero.mpr hRP
  have h2 := (eq_div_iff hD).mp hp2
  have h3 := (eq_div_iff hD).mp hp3
  have hcoop := stationary_cooperation_change hv
  have hsum : v 0 + v 1 + v 2 + v 3 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using (isStationary_iff.mp hv).2.2
  apply (eq_div_iff hden).mpr
  simp [dotProduct, Fin.sum_univ_four, payoffY_eq_vec]
  linear_combination -(R - P) * hcoop + v 1 * h2 + v 2 * h3 +
    ((1 - p 0) * P + p 3 * R) * hsum

/-- **Zero-determinant strategies** (Press and Dyson 2012, eq. (7)). Let `p` be a memory-one
strategy with `p̃ = α S_X + β S_Y + γ 1` for reals `α, β, γ` and payoffs `R, S, T, P`. Then for
every memory-one strategy `q` of Y and every stationary distribution `v` of `M(p, q)`, the long-run
scores `s_X = v · S_X`, `s_Y = v · S_Y` satisfy `α s_X + β s_Y + γ = 0`. No nondegeneracy assumption
`D(p, q, 1) ≠ 0` is needed: every stationary `v` satisfies `v · p̃ = 0`, since `p̃` is the sum of
the first two columns of `M(p, q) - I`.

Source: Press and Dyson (2012), "Zero-determinant strategies", eq. (7). -/
public theorem zeroDeterminant_linear_relation {R S T P α β γ : ℝ} {p : Fin 4 → ℝ}
    (hp : IsStrategy p)
    (hzd : pTilde p = fun i => α * payoffX R S T P i + β * payoffY R S T P i + γ)
    {q : Fin 4 → ℝ} (hq : IsStrategy q) {v : Fin 4 → ℝ}
    (hv : IsStationary (markovMatrix p q) v) :
    α * (v ⬝ᵥ payoffX R S T P) + β * (v ⬝ᵥ payoffY R S T P) + γ = 0 := by
  have _ := hp
  have _ := hq
  have hzero : v ⬝ᵥ pTilde p = 0 := by
    simpa only [dotProduct, Fin.sum_univ_four,
      pTilde_apply_of_lt_two p 0 (by decide), pTilde_apply_of_lt_two p 1 (by decide),
      pTilde_apply_of_two_le p 2 (by decide), pTilde_apply_of_two_le p 3 (by decide)] using
      stationary_cooperation_change hv
  have hsum : v 0 + v 1 + v 2 + v 3 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using (isStationary_iff.mp hv).2.2
  rw [hzd] at hzero
  simp only [dotProduct, Fin.sum_univ_four,
    ZeroDeterminantStrategyMarginals.payoffX_apply_one] at hzero ⊢
  linear_combination hzero - γ * hsum

end Domains.Biology.Ecology.ZeroDeterminantStrategyEqualizerScore
