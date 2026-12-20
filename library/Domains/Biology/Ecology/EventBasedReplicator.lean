/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.LifeTable
public import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Dynamics.EquilibriumStability

import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Transform
import Mathlib.Tactic
import MathlibExt.Analysis.ODE.ScalarAutonomous

/-!
# Replicator dynamics from interaction rates with density-dependent recruitment

Argasinski and Broom (2018) build eco-evolutionary game dynamics from the rates at which
individuals take part in events. An event of a given type happens to an individual at some rate,
yields on average some newborns and kills its participant with some probability; the rate times
the newborns is a per-capita fertility rate, the rate times the death probability a per-capita
mortality rate, and the per-capita growth rate is the sum over the event types of the fertility
rate minus the mortality rate (the source's Eq. (1)).

Here the individuals, of strategies `i : ι`, play a focal game at rate `τ_F` and take part in
background events, lumped into one class, at rate `τ_B`; a background event yields `W_B` newborns
on average and kills with probability `d_B`. In a focal game against an opponent of strategy `j`,
a strategy-`i` individual survives with probability `s_i(e_j)` and a survivor produces `W_i(e_j)`
newborns; `s_i(q)` is its survival payoff and `V_i(q) = ∑_j q_j s_i(e_j) W_i(e_j)` its
mortality–fertility trade-off when the strategy frequencies are `q`. Every newborn is recruited
with the juvenile survival `1 - n/K`, where `n` is the population size and `K` the carrying
capacity. The abundances `n_i` then solve the source's Eq. (3) (`Model.IsSolution`):

  `n_i' = n_i [τ_F (V_i(q) (1 - n/K) - (1 - s_i(q))) + τ_B (W_B (1 - n/K) - d_B)]`.

Rescale time by `τ_F > 0` and write `θ = τ_B / τ_F`, `Φ = θ W_B` and `Ψ = θ d_B`. At every time
at which `n ≠ 0`, the frequencies `q_i = n_i / n` and the size `n` then solve the source's
Eqs (6) and (7) (`Model.frequencyField`, `Model.sizeField`). The frequency field is the replicator
field (`replicatorField`) of the trade-off matrix `A_{ij} = s_i(e_j) W_i(e_j)`, weighted by the
juvenile survival, plus the replicator term of the survival payoffs. For `K > 0` and fixed `q`
with `c = Φ + ∑_i q_i V_i(q) > 0`, the size equation is logistic, `n' = n c (ñ - n) / K`, with the
density nullcline `ñ` of Eq. (8) (`Model.nullcline`): a solution with `n(0) > 0` exists for all
`t ≥ 0`, and it tends to `ñ` if `ñ > 0` and to `0` if `ñ ≤ 0`.

## Main definitions

* `Model`: the rates, payoffs and carrying capacity.
* `Model.IsSolution`: the per-strategy growth equations, Eq. (3), on `[0, ∞)`.
* `Model.frequencyField`, `Model.sizeField`: the right-hand sides of Eqs (6) and (7).
* `Model.nullcline`: the density nullcline, Eq. (8).

## Main results

* `Model.replicator_equations_and_size_attraction`: rescaling time by `τ_F > 0` turns Eq. (3) into
  Eq. (4); at every time with `n ≠ 0` the frequencies and the size solve Eqs (6) and (7); and, for
  `K > 0` and fixed `q` with `c > 0`, the size equation is logistic, has a unique solution on
  `[0, ∞)` from every `n(0) > 0`, and `ñ` (if `ñ > 0`) or `0` (if `ñ ≤ 0`) is Lyapunov stable and
  attracts every solution with `n(0) > 0`.

## Conventions

* A solution on `[0, ∞)` is an integral curve there (`IsIntegralCurveOn _ _ (Set.Ici 0)`): at
  every `t ≥ 0` it has the derivative given by the equation within `[0, ∞)`, one-sided at `0`,
  as in `MathlibExt.Analysis.ODE.ScalarAutonomous`.
* The population size is `n = ∑_i n_i`, and the frequencies are the population shares
  `q_i = n_i / n` (`MathlibExt.Biology.Demography.LifeTable.populationShare`), with `x / 0 = 0`,
  so all of them vanish when `n = 0`; the frequency and size equations are stated at the times
  with `n ≠ 0`. Likewise `θ = 0` when `τ_F = 0`, and the juvenile survival `1 - n/K` is `1` when
  `K = 0`.
* The source obtains Eq. (1) by letting the events of each type occur as independent Poisson
  processes and adding up their mean outcomes. The model here is the resulting system of
  differential equations, Eq. (3); nothing is proved about the event processes themselves.
* Background events of several types `k` enter the growth equations only through their total
  rate `τ_B = ∑_k τ_B^k` and the rate-weighted means `W_B = ∑_k τ_B^k W_B^k / τ_B` and
  `d_B = ∑_k τ_B^k d_B^k / τ_B`, since `∑_k τ_B^k (W_B^k J - d_B^k) = τ_B (W_B J - d_B)` for every
  `J` when `τ_B ≠ 0`; the model takes `τ_B`, `W_B` and `d_B` as its background parameters, as the
  source does from its Eq. (2) on.
* The rates, payoffs and carrying capacity are arbitrary real numbers, `s` an arbitrary function
  of the frequencies and `W` an arbitrary matrix; each result states the conditions it needs.

## References

* K. Argasinski and M. Broom, *Interaction rates, vital rates, background fitness and replicator
  dynamics: how to embed evolutionary game structure into realistic population dynamics*,
  Theory Biosci. 137 (2018) 33–50, doi:10.1007/s12064-017-0257-y: The general model, Eqs (1)–(8),
  and Appendix 3 (the Hawk–Dove example).
-/

@[expose] public section

open Set Filter Topology Matrix
open MathlibExt.Dynamics.EquilibriumStability MathlibExt.Analysis.ODE
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (replicatorField replicatorField_apply)
open MathlibExt.Biology.Demography.LifeTable (populationShare sum_populationShare)

namespace Domains.Biology.Ecology.EventBasedReplicator

/-- **Event-based focal-game model with background events and density-dependent recruitment**
(Argasinski and Broom 2018). Individuals of the strategies `i : ι` play a focal game at rate
`τ_F` (`focalRate`) and take part in background events at rate `τ_B` (`backgroundRate`). A
background event yields on average `W_B` newborns (`backgroundFertility`) and kills its
participant with probability `d_B` (`backgroundDeath`). In a focal game against an opponent of
strategy `j`, a strategy-`i` individual survives with probability `s_i(e_j)` and a survivor
produces `W_i(e_j)` newborns (`fertility i j`), where `e_j` is the frequency vector with all
weight on `j`; `s_i(q)` (`survival q i`) is the survival payoff of strategy `i` at the strategy
frequencies `q`. Newborns are recruited with the juvenile survival `1 - n / K`, where `n` is the
population size and `K` (`capacity`) the carrying capacity (with `x / 0 = 0`, the juvenile
survival is `1` when `K = 0`).

These readings are the model's: the fields are arbitrary real numbers, `survival` an arbitrary
function and `fertility` an arbitrary matrix, and each result states the conditions it needs.

Source: K. Argasinski and M. Broom, Theory Biosci. 137 (2018) 33–50, The general model,
Eqs (1)–(3). -/
structure Model (ι : Type*) where
  /-- The focal-game rate `τ_F` (in the model, the rate at which an individual plays the focal
  game). -/
  focalRate : ℝ
  /-- The background rate `τ_B` (in the model, the rate at which an individual takes part in
  background events). -/
  backgroundRate : ℝ
  /-- The background fertility payoff `W_B` (in the model, the mean number of newborns per
  background event). -/
  backgroundFertility : ℝ
  /-- The background mortality payoff `d_B` (in the model, the probability that a background
  event kills its participant). -/
  backgroundDeath : ℝ
  /-- The survival payoff: `survival q i` is `s_i(q)` (in the model, the probability that a
  strategy-`i` individual survives a focal game at the strategy frequencies `q`). -/
  survival : (ι → ℝ) → ι → ℝ
  /-- The fertility payoff: `fertility i j` is `W_i(e_j)` (in the model, the number of newborns
  that a strategy-`i` survivor of a focal game against strategy `j` produces). -/
  fertility : Matrix ι ι ℝ
  /-- The carrying capacity `K` of the juvenile survival `1 - n / K`. -/
  capacity : ℝ

variable {ι : Type*}

namespace Model

variable (M : Model ι)

-- The trade-off matrix `A i j = s_i(e_j) W_i(e_j)`, with `e_j = Pi.single j 1`.
def tradeOffMatrix [DecidableEq ι] : Matrix ι ι ℝ :=
  Matrix.of fun i j => M.survival (Pi.single j 1) i * M.fertility i j

-- The ratio `θ = τ_B / τ_F` of the rates (`0` when `τ_F = 0`).
noncomputable def rateRatio : ℝ := M.backgroundRate / M.focalRate

-- The background fertility rate `Φ = θ W_B`.
noncomputable def backgroundFertilityRate : ℝ := M.rateRatio * M.backgroundFertility

-- The background mortality rate `Ψ = θ d_B`.
noncomputable def backgroundMortalityRate : ℝ := M.rateRatio * M.backgroundDeath

variable [Fintype ι] [DecidableEq ι]

-- The per-capita growth rate of strategy `i` at the abundances `x`, in the time of Eq. (3): the
-- focal-game rate `τ_F` times the fertility term `V_i(q) (1 - n/K)` minus the mortality term
-- `1 - s_i(q)`, plus the background rate `τ_B` times `W_B (1 - n/K)` minus `d_B`.
noncomputable def growthRate (x : ι → ℝ) (i : ι) : ℝ :=
  M.focalRate * ((M.tradeOffMatrix *ᵥ populationShare x) i * (1 - (∑ j, x j) / M.capacity) -
      (1 - M.survival (populationShare x) i)) +
    M.backgroundRate * (M.backgroundFertility * (1 - (∑ j, x j) / M.capacity) - M.backgroundDeath)

-- The right-hand side `x i * growthRate x i` of Eq. (3).
noncomputable def field (x : ι → ℝ) : ι → ℝ := fun i => x i * M.growthRate x i

/-- **Per-strategy growth equations of the event-based focal-game model** (Argasinski and Broom
2018, Eq. (3)). `n : ℝ → ι → ℝ` gives the abundances `n_i(t)` of the strategies, and it solves
`n_i' = n_i [τ_F (V_i(q) (1 - n/K) - (1 - s_i(q))) + τ_B (W_B (1 - n/K) - d_B)]` on `[0, ∞)`: at
every `t ≥ 0` it has this derivative within `[0, ∞)` (one-sided at `t = 0`). Here
`n = ∑_i n_i` is the population size, `q_i = n_i / n` are the frequencies (the population shares
`populationShare (n t)`) and `V_i(q) = ∑_j q_j s_i(e_j) W_i(e_j)`; with `x / 0 = 0`, all frequencies
are `0` when `n = 0`, and `1 - n/K = 1` when `K = 0`. The per-capita rate of strategy `i` is the
focal-game rate `τ_F` times its fertility term `V_i(q) (1 - n/K)` minus its mortality term
`1 - s_i(q)`, plus the background rate `τ_B` times the background fertility term `W_B (1 - n/K)`
minus the background mortality term `d_B`.

Source: K. Argasinski and M. Broom, Theory Biosci. 137 (2018) 33–50, Eqs (1)–(3). -/
def IsSolution (n : ℝ → ι → ℝ) : Prop := IsIntegralCurveOn n (fun _ => M.field) (Ici 0)

-- The right-hand side of the source's Eq. (4), in the time rescaled by `τ_F`:
-- `x i ((V_i(q) + Φ) (1 - n/K) - (1 - s_i(q)) - Ψ)`.
noncomputable def rescaledField (x : ι → ℝ) : ι → ℝ := fun i =>
  x i * (((M.tradeOffMatrix *ᵥ populationShare x) i + M.backgroundFertilityRate) *
      (1 - (∑ j, x j) / M.capacity) - (1 - M.survival (populationShare x) i) -
        M.backgroundMortalityRate)

/-- **Frequency field of the event-based focal-game model** (Argasinski and Broom 2018,
Eq. (6)). At the population size `N` and the frequencies `q` it is
`(1 - N/K) F(q) + G(q)` (with `x / 0 = 0`, so `1 - N/K = 1` when `K = 0`), where `F` is the
replicator field (`replicatorField`) of the trade-off matrix `A` with entries
`A_{ij} = s_i(e_j) W_i(e_j)`, so that `F_i(q) = q_i ((A q)_i - q · A q)`, and
`G_i(q) = q_i (s_i(q) - ∑_j q_j s_j(q))`. With
`V_i(q) = (A q)_i = ∑_j q_j s_i(e_j) W_i(e_j)`, its coordinates are
`q_i [(V_i(q) - ∑_j q_j V_j(q)) (1 - N/K) + s_i(q) - ∑_j q_j s_j(q)]`.

Source: K. Argasinski and M. Broom, Theory Biosci. 137 (2018) 33–50, Eq. (6). -/
noncomputable def frequencyField (N : ℝ) (q : ι → ℝ) : ι → ℝ :=
  (1 - N / M.capacity) • replicatorField M.tradeOffMatrix q +
    fun i => q i * (M.survival q i - ∑ j, q j * M.survival q j)

/-- **Size field of the event-based focal-game model** (Argasinski and Broom 2018, Eq. (7)). At
the frequencies `q` and the population size `N` it is
`N [(Φ + ∑_i q_i V_i(q)) (1 - N/K) + ∑_i q_i s_i(q) - 1 - Ψ]`, where
`V_i(q) = ∑_j q_j s_i(e_j) W_i(e_j)`, `θ = τ_B / τ_F`, `Φ = θ W_B` and `Ψ = θ d_B` (with
`x / 0 = 0`, `θ = 0` when `τ_F = 0`, and `1 - N/K = 1` when `K = 0`).

Source: K. Argasinski and M. Broom, Theory Biosci. 137 (2018) 33–50, Eq. (7). -/
noncomputable def sizeField (q : ι → ℝ) (N : ℝ) : ℝ :=
  N * ((M.backgroundFertilityRate + ∑ i, q i * (M.tradeOffMatrix *ᵥ q) i) *
      (1 - N / M.capacity) + ∑ i, q i * M.survival q i - 1 - M.backgroundMortalityRate)

/-- **Density nullcline of the event-based focal-game model** (Argasinski and Broom 2018,
Eq. (8)). At the frequencies `q` it is
`ñ = (1 - (Ψ + 1 - ∑_i q_i s_i(q)) / (Φ + ∑_i q_i V_i(q))) K`, with `V_i`, `Φ` and `Ψ` as for the
size field (`sizeField`). With `x / 0 = 0`, `ñ = K` when `Φ + ∑_i q_i V_i(q) = 0`.

Source: K. Argasinski and M. Broom, Theory Biosci. 137 (2018) 33–50, Eq. (8). -/
noncomputable def nullcline (q : ι → ℝ) : ℝ :=
  (1 - (M.backgroundMortalityRate + 1 - ∑ i, q i * M.survival q i) /
    (M.backgroundFertilityRate + ∑ i, q i * (M.tradeOffMatrix *ᵥ q) i)) * M.capacity

/-! ### The trade-off payoff and the frequency field -/

-- `V_i(q) = (A q)_i = ∑_j q_j s_i(e_j) W_i(e_j)` for the trade-off matrix `A`.
theorem tradeOffMatrix_mulVec_apply (q : ι → ℝ) (i : ι) :
    (M.tradeOffMatrix *ᵥ q) i = ∑ j, q j * M.survival (Pi.single j 1) i * M.fertility i j := by
  simp only [tradeOffMatrix, mulVec, dotProduct, of_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

-- The coordinates of the frequency field, in the source's form.
theorem frequencyField_apply (N : ℝ) (q : ι → ℝ) (i : ι) :
    M.frequencyField N q i = q i * (((M.tradeOffMatrix *ᵥ q) i -
      ∑ j, q j * (M.tradeOffMatrix *ᵥ q) j) * (1 - N / M.capacity) +
        (M.survival q i - ∑ j, q j * M.survival q j)) := by
  simp only [frequencyField, Pi.add_apply, Pi.smul_apply, smul_eq_mul, replicatorField_apply,
    dotProduct]
  ring

/-! ### Rescaling time by the focal-game rate -/

-- For `τ_F ≠ 0` the right-hand side of Eq. (3) is `τ_F` times that of Eq. (4).
theorem field_eq_smul_rescaledField (hτ : M.focalRate ≠ 0) (x : ι → ℝ) :
    M.field x = M.focalRate • M.rescaledField x := by
  funext i
  simp only [field, rescaledField, growthRate, backgroundFertilityRate, backgroundMortalityRate,
    rateRatio, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

-- For `τ_F > 0`, the rescaled abundances `t ↦ n (t / τ_F)` of a solution of Eq. (3) solve
-- Eq. (4) on `[0, ∞)`.
theorem IsSolution.rescale (hτ : 0 < M.focalRate) {n : ℝ → ι → ℝ} (hn : M.IsSolution n) :
    IsIntegralCurveOn (fun t => n (t / M.focalRate)) (fun _ => M.rescaledField) (Ici 0) := by
  have h := (isIntegralCurveOn_comp_mul_ne_zero (inv_ne_zero hτ.ne')).2 hn
  rw [inv_inv, LinearOrderedField.smul_Ici hτ, mul_zero] at h
  intro t ht
  convert h t ht using 1
  · funext u
    simp only [Function.comp_apply, div_eq_mul_inv]
  · simp only [Function.comp_apply, Pi.smul_apply, field_eq_smul_rescaledField M hτ.ne',
      smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, div_eq_mul_inv]

/-! ### Frequencies and size -/

-- When `n = ∑_j n_j ≠ 0`, `n_i = n q_i` for the population shares `q = populationShare n`.
omit [DecidableEq ι] in
private theorem sum_mul_populationShare {x : ι → ℝ} (hx : ∑ j, x j ≠ 0) (i : ι) :
    (∑ j, x j) * populationShare x i = x i := by
  simp only [populationShare]
  field_simp

-- The coordinate `i` of the rescaled field, unfolded.
private theorem rescaledField_eq (x : ι → ℝ) (i : ι) :
    M.rescaledField x i = x i * (((M.tradeOffMatrix *ᵥ populationShare x) i +
      M.backgroundFertilityRate) * (1 - (∑ j, x j) / M.capacity) -
        (1 - M.survival (populationShare x) i) - M.backgroundMortalityRate) :=
  rfl

-- When `∑_j x_j ≠ 0`, the rescaled field sums to the size field.
theorem sum_rescaledField {x : ι → ℝ} (hx : ∑ j, x j ≠ 0) :
    ∑ i, M.rescaledField x i = M.sizeField (populationShare x) (∑ j, x j) := by
  set q := populationShare x
  set N := ∑ j, x j
  set J := 1 - N / M.capacity
  have hterm : ∀ i, M.rescaledField x i = N * (J * (q i * (M.tradeOffMatrix *ᵥ q) i) +
      (M.backgroundFertilityRate * J - 1 - M.backgroundMortalityRate) * q i +
        q i * M.survival q i) := by
    intro i
    rw [rescaledField_eq, ← sum_mul_populationShare hx i]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_populationShare hx]
  simp only [sizeField]
  ring

-- When `∑_j x_j ≠ 0`, the quotient rule for `q_i = x_i / ∑_j x_j` gives the frequency field.
theorem frequencyField_eq_div {x : ι → ℝ} (hx : ∑ j, x j ≠ 0) (i : ι) :
    M.frequencyField (∑ j, x j) (populationShare x) i =
      (M.rescaledField x i * ∑ j, x j - x i * ∑ j, M.rescaledField x j) / (∑ j, x j) ^ 2 := by
  rw [sum_rescaledField M hx, frequencyField_apply, rescaledField_eq,
    ← sum_mul_populationShare hx i, eq_div_iff (pow_ne_zero 2 hx)]
  simp only [sizeField]
  ring

-- At a time of nonzero size, the frequencies and the size of a solution of the rescaled
-- equations have the derivatives that the frequency and size fields give.
theorem hasDerivWithinAt_populationShare_sum {m : ℝ → ι → ℝ}
    (hm : IsIntegralCurveOn m (fun _ => M.rescaledField) (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (hN : ∑ j, m t j ≠ 0) :
    (∀ i, HasDerivWithinAt (fun u => populationShare (m u) i)
      (M.frequencyField (∑ j, m t j) (populationShare (m t)) i) (Ici 0) t) ∧
    HasDerivWithinAt (fun u => ∑ j, m u j) (M.sizeField (populationShare (m t)) (∑ j, m t j))
      (Ici 0) t := by
  have hi : ∀ i, HasDerivWithinAt (fun u => m u i) (M.rescaledField (m t) i) (Ici 0) t :=
    hasDerivWithinAt_pi.1 (hm t ht)
  have hs : HasDerivWithinAt (fun u => ∑ j, m u j) (∑ i, M.rescaledField (m t) i) (Ici 0) t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => hi i
  refine ⟨fun i => ?_, sum_rescaledField M hN ▸ hs⟩
  rw [frequencyField_eq_div M hN]
  exact (hi i).div hs hN

/-! ### The size equation for fixed frequencies -/

variable {M}

-- With `c = Φ + ∑ q_i V_i ≠ 0` and `K ≠ 0`, the size field is logistic, `n c (ñ - n) / K`.
theorem sizeField_eq_logistic (q : ι → ℝ)
    (hc : M.backgroundFertilityRate + ∑ i, q i * (M.tradeOffMatrix *ᵥ q) i ≠ 0)
    (hK : M.capacity ≠ 0) (N : ℝ) :
    M.sizeField q N = N * (M.backgroundFertilityRate + ∑ i, q i * (M.tradeOffMatrix *ᵥ q) i) *
      (M.nullcline q - N) / M.capacity := by
  simp only [sizeField, nullcline]
  field_simp
  ring

-- The size field is a polynomial in `n`, hence locally Lipschitz.
theorem locallyLipschitz_sizeField (q : ι → ℝ) : LocallyLipschitz (M.sizeField q) := by
  have h : ContDiff ℝ 1 (M.sizeField q) := by
    unfold sizeField
    fun_prop
  exact h.locallyLipschitz

theorem sizeField_zero (q : ι → ℝ) : M.sizeField q 0 = 0 := by
  simp [sizeField]

section Signs

-- Throughout this section `K > 0` and `c = Φ + ∑_i q_i V_i(q) > 0` (the hypotheses `hK`, `hc`).

variable {q : ι → ℝ} (hK : 0 < M.capacity)
  (hc : 0 < M.backgroundFertilityRate + ∑ i, q i * (M.tradeOffMatrix *ᵥ q) i)
include hK hc

-- For `K > 0` and `c > 0`, the size field vanishes at `ñ`, is positive on `(0, ñ)` and is
-- negative above `max 0 ñ`.
theorem sizeField_nullcline : M.sizeField q (M.nullcline q) = 0 := by
  rw [sizeField_eq_logistic q hc.ne' hK.ne', sub_self, mul_zero, zero_div]

theorem sizeField_pos {y : ℝ} (hy : 0 < y) (hyn : y < M.nullcline q) : 0 < M.sizeField q y := by
  rw [sizeField_eq_logistic q hc.ne' hK.ne']
  exact div_pos (mul_pos (mul_pos hy hc) (sub_pos.2 hyn)) hK

theorem sizeField_neg {y : ℝ} (hy : 0 < y) (hyn : M.nullcline q < y) : M.sizeField q y < 0 := by
  rw [sizeField_eq_logistic q hc.ne' hK.ne']
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hy hc) (sub_neg.2 hyn)) hK

-- For `K > 0` and `c > 0`, from every `n₀ > 0` the size equation has a solution on `[0, ∞)`.
theorem exists_isIntegralCurveOn_sizeField {N₀ : ℝ} (hN₀ : 0 < N₀) :
    ∃ N : ℝ → ℝ, N 0 = N₀ ∧ IsIntegralCurveOn N (fun _ => M.sizeField q) (Ici 0) := by
  have hhi0 : N₀ ≤ max N₀ (M.nullcline q) := le_max_left _ _
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    ((locallyLipschitz_sizeField (M := M) q).locallyLipschitzOn
      (s := Icc 0 (max N₀ (M.nullcline q))))
  have hhi : M.sizeField q (max N₀ (M.nullcline q)) ≤ 0 := by
    rw [sizeField_eq_logistic q hc.ne' hK.ne']
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hN₀.le.trans hhi0) hc.le) (sub_nonpos.2 (le_max_right _ _))) hK.le
  obtain ⟨N, hN0, -, hN⟩ := exists_forall_hasDerivAt_mem_Icc (hN₀.le.trans hhi0) hL
    (sizeField_zero q).ge hhi 0 (x₀ := N₀) ⟨hN₀.le, hhi0⟩
  exact ⟨N, hN0, fun t ht => (hN t ht).hasDerivWithinAt⟩

-- For `K > 0`, `c > 0` and `ñ > 0`, every solution with `n(0) > 0` tends to `ñ`.
theorem tendsto_nullcline (hpos : 0 < M.nullcline q) {N : ℝ → ℝ}
    (hN : IsIntegralCurveOn N (fun _ => M.sizeField q) (Ici 0)) (hN0 : 0 < N 0) :
    Tendsto N atTop (𝓝 (M.nullcline q)) := by
  rcases le_total (N 0) (M.nullcline q) with h | h
  · exact (tendsto_of_forall_mem_Ico_pos (locallyLipschitz_sizeField q) hN h
      (sizeField_nullcline hK hc) fun _ hy => sizeField_pos hK hc (hN0.trans_le hy.1) hy.2).2.2
  · exact (tendsto_of_forall_mem_Ioc_neg (locallyLipschitz_sizeField q) hN h
      (sizeField_nullcline hK hc) fun _ hy => sizeField_neg hK hc (hpos.trans hy.1) hy.1).2.2

-- For `K > 0`, `c > 0` and `ñ ≤ 0`, every solution with `n(0) > 0` decreases to `0`, staying in
-- `[0, n(0)]`.
theorem tendsto_zero (hnonpos : M.nullcline q ≤ 0) {N : ℝ → ℝ}
    (hN : IsIntegralCurveOn N (fun _ => M.sizeField q) (Ici 0)) (hN0 : 0 < N 0) :
    AntitoneOn N (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), N t ∈ Icc 0 (N 0)) ∧
      Tendsto N atTop (𝓝 0) :=
  tendsto_of_forall_mem_Ioc_neg (locallyLipschitz_sizeField q) hN hN0.le (sizeField_zero q)
    fun _ hy => sizeField_neg hK hc hy.1 (hnonpos.trans_lt hy.1)

-- For `K > 0`, `c > 0` and `ñ > 0`, `ñ` is Lyapunov stable and attracts every solution with
-- `n(0) > 0`.
theorem isGloballyStable_nullcline (hpos : 0 < M.nullcline q) :
    IsGloballyStable (fun N => IsIntegralCurveOn N (fun _ => M.sizeField q) (Ici 0))
      (M.nullcline q) (Ioi 0) :=
  ⟨(isLyapunovStable_of_pos_of_neg (locallyLipschitz_sizeField q) hpos
      (lt_add_one (M.nullcline q)) (sizeField_nullcline hK hc)
      (fun _ hy => sizeField_pos hK hc hy.1 hy.2)
      (fun _ hy => sizeField_neg hK hc (hpos.trans hy.1) hy.1) (Ioi 0)).1,
    fun _ hN hN0 => tendsto_nullcline hK hc hpos hN hN0⟩

-- For `K > 0`, `c > 0` and `ñ ≤ 0`, `0` is Lyapunov stable and attracts every solution with
-- `n(0) > 0`.
theorem isGloballyStable_zero (hnonpos : M.nullcline q ≤ 0) :
    IsGloballyStable (fun N => IsIntegralCurveOn N (fun _ => M.sizeField q) (Ici 0)) 0
      (Ioi 0) := by
  refine ⟨fun ε hε => ⟨ε, hε, fun p hp hp0 hpε t ht => ?_⟩,
    fun _ hN hN0 => (tendsto_zero hK hc hnonpos hN hN0).2.2⟩
  have hb := (tendsto_zero hK hc hnonpos hp hp0).2.1 t ht
  rw [sub_zero, abs_of_pos (mem_Ioi.1 hp0)] at hpε
  rw [sub_zero, abs_of_nonneg hb.1]
  exact hb.2.trans_lt hpε

end Signs

/-! ### The proposition -/

/-- **Frequency and size equations of the event-based focal-game model and the size attractor**
(Argasinski and Broom 2018, Eqs (4)–(8)). Write `V_i(q) = ∑_j q_j s_i(e_j) W_i(e_j)`,
`θ = τ_B / τ_F`, `Φ = θ W_B` and `Ψ = θ d_B`, and let `A` be the trade-off matrix, with entries
`A_{ij} = s_i(e_j) W_i(e_j)`. With `x / 0 = 0`, `θ = 0` when `τ_F = 0` and `1 - N/K = 1` when
`K = 0`.

1. Let `τ_F > 0` and let `n` solve the per-strategy growth equations (`IsSolution`). In the time
   rescaled by `τ_F`, the abundances are `m_i(t) = n_i(t / τ_F)`, the population size is
   `N(t) = ∑_i m_i(t)` and the frequencies are the population shares `q_i(t) = m_i(t) / N(t)`
   (`populationShare`; all `0` when `N(t) = 0`). Each strategy solves
   `m_i' = m_i [(V_i(q) + Φ) (1 - N/K) - (1 - s_i(q)) - Ψ]` on `[0, ∞)`.
2. In the setting of item 1, at every `t ≥ 0` with `N(t) ≠ 0`, the frequencies and the size
   have, within `[0, ∞)`, the derivatives `q_i' = (frequencyField N q)_i` and
   `N' = sizeField q N`:
   `q_i' = q_i [(V_i(q) - ∑_j q_j V_j(q)) (1 - N/K) + s_i(q) - ∑_j q_j s_j(q)]` and
   `N' = N [(Φ + ∑_i q_i V_i(q)) (1 - N/K) + ∑_i q_i s_i(q) - 1 - Ψ]`.
3. For every size `N`, every vector `q` and every `i`, the coordinate `i` of the frequency field
   `(1 - N/K) F(q) + G(q)` (with `F` the replicator field of `A`) is
   `q_i [(V_i(q) - ∑_j q_j V_j(q)) (1 - N/K) + s_i(q) - ∑_j q_j s_j(q)]`, and `V_i(q) = (A q)_i`.
4. Let `K > 0`, fix any vector `q` with `c = Φ + ∑_i q_i V_i(q) > 0`, and let
   `ñ = (1 - (Ψ + 1 - ∑_i q_i s_i(q)) / c) K` be the density nullcline (`nullcline`). For the
   size equation `N' = sizeField q N` with `q` held fixed:
   * `sizeField q N = N c (ñ - N) / K` for every `N`: the equation is logistic;
   * from every `N(0) > 0` it has a solution on `[0, ∞)`, and two solutions on `[0, ∞)` with the
     same initial value agree there;
   * if `ñ > 0`, then `ñ` is Lyapunov stable for the solutions with `N(0) > 0` and attracts every
     one of them;
   * if `ñ ≤ 0`, then `0` is Lyapunov stable for the solutions with `N(0) > 0` and attracts every
     one of them: the population dies out.

A solution on `[0, ∞)` has, at every `t ≥ 0`, the derivative the equation gives within `[0, ∞)`
(one-sided at `t = 0`).

Source: K. Argasinski and M. Broom, Theory Biosci. 137 (2018) 33–50, The general model,
Eqs (4)–(8). The source calls `ñ` the attractor of the population size without a sign
condition; for `ñ ≤ 0` the size tends to `0` instead, as in the source's Fig. 6. The Lyapunov
stability and the existence and uniqueness of the solutions are derived here. -/
theorem replicator_equations_and_size_attraction (M : Model ι) :
    (0 < M.focalRate → ∀ n : ℝ → ι → ℝ, M.IsSolution n →
      IsIntegralCurveOn (fun t => n (t / M.focalRate)) (fun _ => M.rescaledField) (Ici 0) ∧
      ∀ t, 0 ≤ t → ∑ j, n (t / M.focalRate) j ≠ 0 →
        (∀ i, HasDerivWithinAt (fun u => populationShare (n (u / M.focalRate)) i)
          (M.frequencyField (∑ j, n (t / M.focalRate) j) (populationShare (n (t / M.focalRate))) i)
            (Ici 0) t) ∧
        HasDerivWithinAt (fun u => ∑ j, n (u / M.focalRate) j)
          (M.sizeField (populationShare (n (t / M.focalRate))) (∑ j, n (t / M.focalRate) j))
            (Ici 0) t) ∧
    (∀ (N : ℝ) (q : ι → ℝ) (i : ι), M.frequencyField N q i =
      q i * (((M.tradeOffMatrix *ᵥ q) i - ∑ j, q j * (M.tradeOffMatrix *ᵥ q) j) *
        (1 - N / M.capacity) + (M.survival q i - ∑ j, q j * M.survival q j))) ∧
    (∀ (q : ι → ℝ) (i : ι), (M.tradeOffMatrix *ᵥ q) i =
      ∑ j, q j * M.survival (Pi.single j 1) i * M.fertility i j) ∧
    (0 < M.capacity → ∀ q : ι → ℝ,
      0 < M.backgroundFertilityRate + ∑ i, q i * (M.tradeOffMatrix *ᵥ q) i →
      (∀ N, M.sizeField q N = N * (M.backgroundFertilityRate +
        ∑ i, q i * (M.tradeOffMatrix *ᵥ q) i) * (M.nullcline q - N) / M.capacity) ∧
      (∀ N₀, 0 < N₀ → ∃ N : ℝ → ℝ, N 0 = N₀ ∧
        IsIntegralCurveOn N (fun _ => M.sizeField q) (Ici 0)) ∧
      (∀ N N' : ℝ → ℝ, IsIntegralCurveOn N (fun _ => M.sizeField q) (Ici 0) →
        IsIntegralCurveOn N' (fun _ => M.sizeField q) (Ici 0) → N 0 = N' 0 →
          EqOn N N' (Ici 0)) ∧
      (0 < M.nullcline q → IsGloballyStable
        (fun N => IsIntegralCurveOn N (fun _ => M.sizeField q) (Ici 0)) (M.nullcline q)
          (Ioi 0)) ∧
      (M.nullcline q ≤ 0 → IsGloballyStable
        (fun N => IsIntegralCurveOn N (fun _ => M.sizeField q) (Ici 0)) 0 (Ioi 0))) := by
  refine ⟨fun hτ n hn => ⟨hn.rescale M hτ, fun t ht hN => ?_⟩, M.frequencyField_apply,
    M.tradeOffMatrix_mulVec_apply, fun hK q hc => ⟨sizeField_eq_logistic q hc.ne' hK.ne',
      fun _ hN₀ => exists_isIntegralCurveOn_sizeField hK hc hN₀,
      fun _ _ hN hN' h => eqOn_Ici_of_isIntegralCurveOn (locallyLipschitz_sizeField q) hN hN' h,
      isGloballyStable_nullcline hK hc, isGloballyStable_zero hK hc⟩⟩
  exact M.hasDerivWithinAt_populationShare_sum (hn.rescale M hτ) ht hN

end Model

end Domains.Biology.Ecology.EventBasedReplicator
