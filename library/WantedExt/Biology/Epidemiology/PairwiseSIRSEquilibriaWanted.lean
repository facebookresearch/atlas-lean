/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AwarenessSISThreshold
public import Domains.Biology.Epidemiology.PairwiseSIRS
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Block

/-!
# Pairwise SIRS equations: linearization and equilibria

For the pair-approximation SIRS equations on a network in which every node has degree `n > 2`
(`Domains.Biology.Epidemiology.PairwiseSIRS.field`), the statement below gives the linearization
at the disease-free state in infected and uninfected coordinates, and the equilibria for slow
waning of immunity. The other clauses of the source's results that it follows are proved in
`Domains.Biology.Epidemiology.PairwiseSIRS`: well-posedness on the state space (the source's
region `Δ` of Lemma 2 with `[RR] ≥ 0`) for every `ε ≥ 0` and on `Δ` for `ε = 0` (`wellPosed`),
and the thresholds and the edge reproduction number as the spectral radius of the
next-generation matrix (`thresholds`).

The equilibria are counted in the state space. `Δ` has the same equilibria for `ε > 0`, since
an equilibrium in `Δ` has `ε[RR] = γ[IR] ≥ 0`. Instability is the negation of the set-relative
Lyapunov stability `AwarenessSISThresholdWanted.LyapunovStable`.

## References

* H. Jardón-Kojakhmetov, C. Kuehn, A. Pugliese and M. Sensi, *A geometric analysis of the SIRS
  epidemiological model on a homogeneous network*, J. Math. Biol. 83 (2021), Article 37,
  Eqs. (1)–(8), the proof of Proposition 1, and Proposition 4 with Eq. (31),
  https://doi.org/10.1007/s00285-021-01664-5.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PairwiseSIRSEquilibriaWanted

open Domains.Biology.Epidemiology.PairwiseSIRS WantedExt.Biology.Epidemiology

/-- **Pairwise SIRS equations: linearization and equilibria** (Jardón-Kojakhmetov, Kuehn,
Pugliese and Sensi 2021). Let every node of the network have degree `n > 2`, and let the
infection rate be `β ≥ 0` and the recovery rate `γ > 0`. The pairwise SIRS equations with
waning rate `ε` are `x' = f_ε(x)` for the state `x = ([S], [I], [SS], [SI], [II])`, where
`[S]' = -β[SI] + ε(1 - [S] - [I])`, `[I]' = β[SI] - γ[I]`,
`[SS]' = 2ε(n[S] - [SS] - [SI]) - 2β((n - 1)/n)[SS][SI]/[S]`,
`[SI]' = -(γ + β)[SI] + ε(n[I] - [SI] - [II]) + β((n - 1)/n)([SS][SI] - [SI]²)/[S]` and
`[II]' = 2β[SI] - 2γ[II] + 2β((n - 1)/n)[SI]²/[S]`, each quotient by `[S]` being `0` when
`[S] = 0`. Let `F` be the `3 × 3` matrix that is zero except for the entry `β(n - 1)` in its
first row and column, and `V_ε = [[γ + β, 0, -ε], [-β, 2γ, 0], [0, -2γ, γ + ε]]`. Write `Ω'` for
the states with nonnegative entries, `[S] + [I] ≤ 1`, `[SS] + [SI] ≤ n[S]`,
`[SI] + [II] ≤ n[I]` and `(n[S] - [SS] - [SI]) + (n[I] - [SI] - [II]) ≤ n(1 - [S] - [I])`
(that is `[RR] ≥ 0`). A solution in `Ω'` is a path `x` with `x(t) ∈ Ω'` and `x'(t) = f_ε(x(t))`
for all `t ≥ 0` (one-sided at `t = 0`); distances are in the sup norm. Then:

1. **Linearization.** For every `ε ≥ 0`, in the coordinates `([SI], [II]/2, [IR])` (infected,
   with `[IR] = n[I] - [SI] - [II]`) and `([S], [SS])` (uninfected), the derivative of `f_ε` at
   the disease-free state `(1, 0, n, 0, 0)` is block lower triangular with infected block
   `F - V_ε`.
2. **Equilibria for slow waning.** If `β(n - 2)/γ > 1`, there are `ε₀ > 0` and `C` such that for
   every `ε` with `0 < ε < ε₀` the equilibria of the equations in `Ω'` are exactly the
   disease-free state and one endemic state `e = ([S]*, [I]*, [SS]*, [SI]*, [II]*)`, with
   `[I]* > 0`; the disease-free state is unstable relative to the solutions in `Ω'` (it is not
   the case that for every `r > 0` some `δ > 0` keeps every solution in `Ω'` that starts within
   `δ` of it within `r` of it for all `t ≥ 0`); and
   `|[S]* - (n - 1)(γ + β)/((n² - n - 1)β - γ)| ≤ Cε` and
   `|[I]* - ε n((n - 2)β - γ)/(γ((n² - n - 1)β - γ))| ≤ Cε²`. The constants `ε₀` and `C` depend
   on `n`, `β` and `γ` only.

Part 1 is the linearization in the proof of the source's Proposition 1, which takes `ε > 0`;
the source does not prove it for `ε = 0`. Part 2 is the source's Proposition 4 with Eq. (31) and
the instability remark after Remark 7, where the bounds are written `+ O(ε)` and `+ O(ε²)` as
`ε → 0` and the source counts "2 equilibria in the relevant region of R⁵"; this statement reads
that region as `Ω'`, which has the same equilibria as the source's region of Lemma 2 for
`ε > 0`. -/
theorem_wanted pairwiseSIRS_linearization_equilibria (n : ℕ) (hn : 2 < n) (β γ : ℝ)
    (hβ : 0 ≤ β) (hγ : 0 < γ) :
    (∀ ε : ℝ, 0 ≤ ε →
      ∃ (C : Matrix (Fin 2) (Fin 3) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ),
        HasFDerivAt (fun y => toCoords n (field n β γ ε (ofCoords n y)))
          (LinearMap.toContinuousLinearMap
            (Matrix.toLin' (Matrix.fromBlocks (ngmF n β - ngmV β γ ε) 0 C D)))
          (toCoords n (dfe n))) ∧
    (1 < β * (n - 2) / γ → ∃ ε₀ > 0, ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ e : Fin 5 → ℝ, 0 < e 1 ∧
        {x | x ∈ stateSpace n ∧ field n β γ ε x = 0} = {dfe n, e} ∧
        AwarenessSISThresholdWanted.Unstable (field n β γ ε) (stateSpace n) (dfe n) ∧
        |e 0 - (n - 1) * (γ + β) / ((n ^ 2 - n - 1) * β - γ)| ≤ C * ε ∧
        |e 1 - ε * (n * ((n - 2) * β - γ) / (γ * ((n ^ 2 - n - 1) * β - γ)))| ≤ C * ε ^ 2)

end WantedExt.Biology.Epidemiology.PairwiseSIRSEquilibriaWanted
