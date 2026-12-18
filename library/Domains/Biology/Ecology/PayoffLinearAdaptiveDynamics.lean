/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MemoryNAdaptiveDynamics
public import Domains.Biology.Ecology.MoranGameOrderOfLimits
public import Domains.Biology.Ecology.ZeroDeterminantStrategyEqualizerScore
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive dynamics of payoff-linear strategies in the iterated prisoner's dilemma

In the infinitely repeated prisoner's dilemma with stage payoffs `R, S, T, P` after the outcomes
`CC, CD, DC, DD` (own move first), a memory-one strategy `p` is an `(l, s)`-strategy
(`IsPayoffLinear`) if against every memory-one co-player it enforces the linear relation
`π_co - l = s (π_own - l)` between the two players' long-run payoffs, with baseline payoff `l` and
slope `s ∈ [-1, 1]`. Extortioners have `l = P` and `0 < s < 1`, compliers `l = R` and
`0 < s < 1`, and equalizers `s = 0`.

Zero-determinant strategies with a finite slope `s ≠ 1` are `(l, s)`-strategies, with
`-1 ≤ s < 1` and `P ≤ l ≤ R`, and so is unconditional cooperation; unconditional defection is
one exactly when `2P ≤ T + S`, a condition that the source's payoff assumption
`R > (T + S) / 2 > P` includes but that `T > R > P > S` and `2R > T + S` alone do not give (for
`(T, R, P, S) = (5, 4, 3, 0)` its slope is `-3/2`). Two `(l, s)`-strategies with
`s₁ s₂ ≠ 1` determine each other's payoffs, which are those of the source's Eq. (8). The
adaptive dynamics of a resident `(l, s)` with `-1 < s < 1` conserves the slope and moves the
baseline at rate `s / (1 + s)` in an infinite population; in a population of `N ≥ 2` it moves at
rate `((N - 1) s - 1) / ((1 + s) N)` for the source's effective payoff, and at half that rate when
the population follows the weak-selection gradient of the Moran fixation probability.

## Main definitions

* `IsPayoffLinear R S T P p l s`: `p` is an `(l, s)`-strategy.

## Main results

* `isPayoffLinear_of_pTilde_eq`, `isPayoffLinear_allC`, `exists_isPayoffLinear_allD_iff`: the
  zero-determinant strategies, unconditional cooperation and, when `2P ≤ T + S`, unconditional
  defection are payoff-linear.
* `payoffs_of_isPayoffLinear`: the payoffs between two payoff-linear strategies.
* `adaptiveDynamics_payoffLinear`: the selection gradients, for the invasion fitness, the
  effective payoff of a finite population and the weak-selection fixation probability.
* `adaptiveDynamics_payoffLinear_fate`: the slope is conserved, the baseline moves at constant
  speed, and the signs of the rates in finite populations.

## References

* C. Hilbe, M. A. Nowak and A. Traulsen, "Adaptive dynamics of extortion and compliance",
  PLoS ONE 8 (2013), e77886, https://doi.org/10.1371/journal.pone.0077886.
-/

@[expose] public section

namespace Domains.Biology.Ecology.PayoffLinearAdaptiveDynamics

open Matrix Set Filter
open scoped Topology
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
open Domains.Biology.Ecology.ZeroDeterminantStrategyEqualizerScore
open Domains.Biology.Ecology.MemoryNAdaptiveDynamics (selectionGradient selectionGradient_apply
  swapOutcome)
open Domains.Biology.Ecology.MoranGameGraphShapes (fixation)
open Domains.Biology.Ecology.MoranGameOrderOfLimits (hasDerivAt_fixation_weak)

/-! ### Payoff-linear strategies -/

/-- **Payoff-linear strategy.** In the iterated prisoner's dilemma with stage payoffs $R, S, T, P$
after the outcomes CC, CD, DC, DD (own move first), a memory-one strategy $p$, a vector of
cooperation probabilities in $[0, 1]^4$ indexed by the previous outcome, is an $(l, s)$-strategy,
with baseline payoff $l$ and slope $s$ in $[-1, 1]$, if for every memory-one strategy $q$ of the
co-player and every stationary distribution $v$ of the chain of outcomes of $p$ against $q$, the
long-run payoffs $\pi_{\mathrm{own}} = v \cdot (R, S, T, P)$ of $p$ and
$\pi_{\mathrm{co}} = v \cdot (R, T, S, P)$ of the co-player satisfy
$\pi_{\mathrm{co}} - l = s\,(\pi_{\mathrm{own}} - l)$.

Source: introduced here, for the strategies of Eq. (5) of C. Hilbe, M. A. Nowak and
A. Traulsen, "Adaptive dynamics of extortion and compliance", PLoS ONE 8 (2013), e77886 (the
published article, the version read), which are defined there for every real slope. -/
def IsPayoffLinear (R S T P : ℝ) (p : Fin 4 → ℝ) (l s : ℝ) : Prop :=
  IsStrategy p ∧ s ∈ Icc (-1 : ℝ) 1 ∧
    ∀ q, IsStrategy q → ∀ v, IsStationary (markovMatrix p q) v →
      v ⬝ᵥ payoffY R S T P - l = s * (v ⬝ᵥ payoffX R S T P - l)

-- Exchanging the players permutes the chain of outcomes by the swap of `CD` and `DC`.
theorem markovMatrix_swap (p q : Fin 4 → ℝ) (i j : Fin 4) :
    markovMatrix q p i j = markovMatrix p q (swapOutcome i) (swapOutcome j) := by
  fin_cases i <;> fin_cases j <;> simp [markovMatrix_apply, swapOutcome] <;> ring

-- A stationary distribution of `p` against `q`, seen from the co-player, is one of `q`
-- against `p`.
theorem isStationary_swap {p q v : Fin 4 → ℝ} (hv : IsStationary (markovMatrix p q) v) :
    IsStationary (markovMatrix q p) (fun i => v (swapOutcome i)) := by
  obtain ⟨hfix, hnn, hsum⟩ := hv
  have hinv : Function.Involutive swapOutcome := by
    intro i; fin_cases i <;> rfl
  refine ⟨?_, fun i => hnn _, ?_⟩
  · ext j
    simp only [vecMul, dotProduct]
    rw [Finset.sum_congr rfl fun i _ => by rw [markovMatrix_swap p q i j]]
    have h := Equiv.sum_comp (Function.Involutive.toPerm swapOutcome hinv)
      (fun k => v k * markovMatrix p q k (swapOutcome j))
    simp only [Function.Involutive.coe_toPerm] at h
    rw [h]
    exact congrFun hfix (swapOutcome j)
  · have h := Equiv.sum_comp (Function.Involutive.toPerm swapOutcome hinv) v
    simp only [Function.Involutive.coe_toPerm] at h
    rw [h, hsum]

-- Seen from the co-player, the two payoff vectors exchange.
theorem swap_dotProduct (R S T P : ℝ) (v : Fin 4 → ℝ) :
    (fun i => v (swapOutcome i)) ⬝ᵥ payoffX R S T P = v ⬝ᵥ payoffY R S T P ∧
      (fun i => v (swapOutcome i)) ⬝ᵥ payoffY R S T P = v ⬝ᵥ payoffX R S T P := by
  constructor <;> simp [dotProduct, Fin.sum_univ_four, swapOutcome, payoffX, payoffY] <;> ring

/-! ### Members -/

/-- **Zero-determinant strategies are payoff-linear.** Let `T > S` and `R > P`, and let `p` be a
memory-one strategy whose vector `(p_CC - 1, p_CD - 1, p_DC, p_DD)` is
`α (R, S, T, P) + β (R, T, S, P) + γ (1, 1, 1, 1)` with `β ≠ 0` and `α + β ≠ 0`. Then `p` is an
`(l, s)`-strategy with slope `s = -α / β` and baseline payoff `l = -γ / (α + β)`, and moreover
`s < 1` and `P ≤ l ≤ R`.

Source's version: the source assumes `T > R > P > S` and `R > (T + S) / 2 > P` and proves the bounds
on the baseline and the slope under it; the theorem assumes only `T > S` and `R > P`.

Source: C. Hilbe, M. A. Nowak and A. Traulsen, "Adaptive dynamics of extortion and compliance",
PLoS ONE 8 (2013), e77886, Introduction, Eqs. (1) and (2); Results, Eq. (5) and the first line of
Eq. (6); and Methods, Eqs. (12)–(15) (the published article, the version read). -/
theorem isPayoffLinear_of_pTilde_eq {R S T P α β γ : ℝ} (hST : S < T) (hPR : P < R)
    {p : Fin 4 → ℝ} (hp : IsStrategy p)
    (hzd : pTilde p = fun i => α * payoffX R S T P i + β * payoffY R S T P i + γ)
    (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    IsPayoffLinear R S T P p (-γ / (α + β)) (-α / β) ∧ -α / β < 1 ∧
      -γ / (α + β) ∈ Icc P R := by
  have e : ∀ i, pTilde p i = α * payoffX R S T P i + β * payoffY R S T P i + γ :=
    fun i => congrFun hzd i
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp [pTilde, payoffX, payoffY] at e0 e1 e2 e3
  have b0 := hp 0
  have b1 := hp 1
  have b2 := hp 2
  have b3 := hp 3
  simp only [mem_Icc] at b0 b1 b2 b3
  have hab : β ≤ α := by nlinarith
  have hsum : α + β < 0 := by
    rcases lt_or_eq_of_le (show α + β ≤ 0 by nlinarith) with h | h
    · exact h
    · exact absurd h hαβ
  have hβneg : β < 0 := by linarith
  refine ⟨⟨hp, ⟨?_, ?_⟩, fun q hq v hv => ?_⟩, ?_, ?_, ?_⟩
  · rw [le_div_iff_of_neg hβneg]
    linarith
  · rw [div_le_iff_of_neg hβneg]
    linarith
  · have h := zeroDeterminant_linear_relation hp hzd hq hv
    field_simp
    linear_combination (α + β) * h
  · rw [div_lt_iff_of_neg hβneg]
    linarith
  · rw [le_div_iff_of_neg hsum]
    linarith
  · rw [div_le_iff_of_neg hsum]
    linarith

-- A stationary distribution of a strategy that always cooperates puts no mass on `DC`, `DD`;
-- one of a strategy that never cooperates puts no mass on `CC`, `CD`.
theorem stationary_const {c : ℝ} {q v : Fin 4 → ℝ}
    (hv : IsStationary (markovMatrix (fun _ => c) q) v) :
    (c = 1 → v 2 = 0 ∧ v 3 = 0) ∧ (c = 0 → v 0 = 0 ∧ v 1 = 0) := by
  have h0 := congrFun hv.1 0
  have h1 := congrFun hv.1 1
  have h2 := congrFun hv.1 2
  have h3 := congrFun hv.1 3
  simp [vecMul, dotProduct, Fin.sum_univ_four, markovMatrix_apply] at h0 h1 h2 h3
  constructor
  · rintro rfl
    simp at h2 h3
    exact ⟨h2.symm, h3.symm⟩
  · rintro rfl
    simp at h0 h1
    exact ⟨h0.symm, h1.symm⟩

/-- **Unconditional cooperation is payoff-linear.** If `T > R > S` and `2R > T + S`, the strategy
that always cooperates, `(1, 1, 1, 1)`, is an `(l, s)`-strategy with baseline payoff `R` and slope
`-(T - R) / (R - S)`.

Source's version: the source assumes `T > R > P > S` and `R > (T + S) / 2 > P`; the theorem
assumes only `T > R > S` and `2R > T + S`.

Source: C. Hilbe, M. A. Nowak and A. Traulsen, "Adaptive dynamics of extortion and compliance",
PLoS ONE 8 (2013), e77886, Methods, Eq. (16) with `r = 1` and the sentences around it, and Fig. 2
(the published article, the version read). -/
theorem isPayoffLinear_allC {R S T P : ℝ} (hRT : R < T) (hSR : S < R) (h2R : T + S < 2 * R) :
    IsPayoffLinear R S T P (fun _ => 1) R (-(T - R) / (R - S)) := by
  have hRS : 0 < R - S := by linarith
  refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, ⟨?_, ?_⟩, fun q _ v hv => ?_⟩
  · rw [le_div_iff₀ hRS]
    linarith
  · rw [div_le_iff₀ hRS]
    linarith
  · obtain ⟨h2, h3⟩ := (stationary_const hv).1 rfl
    have hs := hv.2.2
    simp only [Fin.sum_univ_four, h2, h3] at hs
    simp only [dotProduct, Fin.sum_univ_four, payoffX, payoffY, h2, h3]
    simp
    field_simp
    linear_combination R * (T - S) * hs

/-- **When unconditional defection is payoff-linear.** If `T > P > S`, the strategy that never
cooperates, `(0, 0, 0, 0)`, is an `(l, s)`-strategy for some baseline payoff `l` and slope `s` if
and only if `2P ≤ T + S`, and then `l = P` and `s = (S - P) / (T - P)`.

Source's version: the source assumes `T > R > P > S` and `R > (T + S) / 2 > P`, so that
`2P < T + S`, and under this assumption states that unconditional defection is payoff-linear,
with these `l` and `s`. That `2P ≤ T + S` is also necessary, and the boundary case `2P = T + S`,
where `s = -1`, are derived here.

Source: C. Hilbe, M. A. Nowak and A. Traulsen, "Adaptive dynamics of extortion and compliance",
PLoS ONE 8 (2013), e77886, Results, the payoff assumption stated with Eq. (6), and Methods,
Eq. (16) with `r = 0` and the sentences around it (the published article, the version read). -/
theorem exists_isPayoffLinear_allD_iff {R S T P : ℝ} (hPT : P < T) (hSP : S < P) :
    ((∃ l s, IsPayoffLinear R S T P (fun _ => 0) l s) ↔ 2 * P ≤ T + S) ∧
      ∀ l s, IsPayoffLinear R S T P (fun _ => 0) l s → l = P ∧ s = (S - P) / (T - P) := by
  have hTP : 0 < T - P := by linarith
  have key : ∀ l s, IsPayoffLinear R S T P (fun _ => 0) l s → l = P ∧ s = (S - P) / (T - P) := by
    intro l s h
    have hDC : IsStationary (markovMatrix (fun _ => 0) (fun _ => 1)) ![0, 0, 1, 0] := by
      refine ⟨?_, ?_, ?_⟩
      · ext j; fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_four, markovMatrix_apply]
      · intro i; fin_cases i <;> simp
      · simp [Fin.sum_univ_four]
    have hDD : IsStationary (markovMatrix (fun _ => 0) (fun _ => 0)) ![0, 0, 0, 1] := by
      refine ⟨?_, ?_, ?_⟩
      · ext j; fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_four, markovMatrix_apply]
      · intro i; fin_cases i <;> simp
      · simp [Fin.sum_univ_four]
    have r1 : S - l = s * (T - l) := by
      simpa [dotProduct, Fin.sum_univ_four, payoffX, payoffY] using
        h.2.2 _ (fun _ => ⟨zero_le_one, le_rfl⟩) _ hDC
    have r2 : P - l = s * (P - l) := by
      simpa [dotProduct, Fin.sum_univ_four, payoffX, payoffY] using
        h.2.2 _ (fun _ => ⟨le_rfl, zero_le_one⟩) _ hDD
    have hs1 : s ≠ 1 := by
      rintro rfl
      linarith
    have hl : l = P := by
      have : (1 - s) * (P - l) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd (by linarith : s = 1) hs1
      · linarith
    subst hl
    refine ⟨rfl, ?_⟩
    rw [eq_div_iff hTP.ne']
    linarith
  refine ⟨⟨fun ⟨l, s, h⟩ => ?_, fun h => ⟨P, (S - P) / (T - P), ?_⟩⟩, key⟩
  · obtain ⟨rfl, rfl⟩ := key l s h
    have := h.2.1.1
    rw [le_div_iff₀ hTP] at this
    linarith
  · refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩, ⟨?_, ?_⟩, fun q _ v hv => ?_⟩
    · rw [le_div_iff₀ hTP]
      linarith
    · rw [div_le_iff₀ hTP]
      linarith
    · obtain ⟨h0, h1⟩ := (stationary_const hv).2 rfl
      have hs := hv.2.2
      simp only [Fin.sum_univ_four, h0, h1] at hs
      simp only [dotProduct, Fin.sum_univ_four, payoffX, payoffY, h0, h1]
      simp
      field_simp
      linear_combination P * (T - S) * hs

/-! ### Payoffs -/

/-- **Payoffs between payoff-linear strategies.** Let `p₁` be an `(l₁, s₁)`-strategy and `p₂` an
`(l₂, s₂)`-strategy with `s₁ s₂ ≠ 1`. For every stationary distribution of the chain of outcomes
of `p₁` against `p₂`, the payoff of `p₁` is `((1 - s₁) s₂ l₁ + (1 - s₂) l₂) / (1 - s₁ s₂)` and
that of `p₂` is `((1 - s₂) s₁ l₂ + (1 - s₁) l₁) / (1 - s₁ s₂)`. In particular, if `l₁ = l₂`, both
players earn `l₁`, whatever their slopes; so an `(l, s)`-strategy with `s² ≠ 1` earns its
baseline payoff `l` against itself.

Source's version: the source states Eq. (8) for the prisoner's dilemma, and remarks in its
Discussion that, of its results, only the characterization of the enforceable pairs in Eq. (6)
depends on the order of the payoffs; the theorem takes any payoffs.

Source: C. Hilbe, M. A. Nowak and A. Traulsen, "Adaptive dynamics of extortion and compliance",
PLoS ONE 8 (2013), e77886, Eqs. (7) and (8) and the remark after them, and the Discussion (the
published article, the version read). -/
theorem payoffs_of_isPayoffLinear {R S T P l₁ s₁ l₂ s₂ : ℝ} {p₁ p₂ v : Fin 4 → ℝ}
    (h₁ : IsPayoffLinear R S T P p₁ l₁ s₁) (h₂ : IsPayoffLinear R S T P p₂ l₂ s₂)
    (hs : s₁ * s₂ ≠ 1) (hv : IsStationary (markovMatrix p₁ p₂) v) :
    v ⬝ᵥ payoffX R S T P = ((1 - s₁) * s₂ * l₁ + (1 - s₂) * l₂) / (1 - s₁ * s₂) ∧
      v ⬝ᵥ payoffY R S T P = ((1 - s₂) * s₁ * l₂ + (1 - s₁) * l₁) / (1 - s₁ * s₂) ∧
      (l₁ = l₂ → v ⬝ᵥ payoffX R S T P = l₁ ∧ v ⬝ᵥ payoffY R S T P = l₁) := by
  have hd : 1 - s₁ * s₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have e1 := h₁.2.2 p₂ h₂.1 v hv
  have e2 := h₂.2.2 p₁ h₁.1 _ (isStationary_swap hv)
  rw [(swap_dotProduct R S T P v).1, (swap_dotProduct R S T P v).2] at e2
  have hx : v ⬝ᵥ payoffX R S T P = ((1 - s₁) * s₂ * l₁ + (1 - s₂) * l₂) / (1 - s₁ * s₂) := by
    rw [eq_div_iff hd]
    linear_combination e2 + s₂ * e1
  have hy : v ⬝ᵥ payoffY R S T P = ((1 - s₂) * s₁ * l₂ + (1 - s₁) * l₁) / (1 - s₁ * s₂) := by
    rw [eq_div_iff hd]
    linear_combination e1 + s₁ * e2
  refine ⟨hx, hy, fun hl => ?_⟩
  subst hl
  constructor
  · rw [hx, div_eq_iff hd]
    ring
  · rw [hy, div_eq_iff hd]
    ring

/-! ### Adaptive dynamics -/

-- The payoff `A(l₁, s₁; l₂, s₂)` of an `(l₁, s₁)`-strategy against an `(l₂, s₂)`-strategy, on
-- traits `x = (l₁, s₁)` and `y = (l₂, s₂)` (Eq. (8) of the source).
noncomputable def traitPayoff (x y : Fin 2 → ℝ) : ℝ :=
  ((1 - x 1) * y 1 * x 0 + (1 - y 1) * y 0) / (1 - x 1 * y 1)

-- The effective payoff of Eq. (10) of the source, in a population of `N` individuals.
noncomputable def effectivePayoff (N : ℕ) (x y : Fin 2 → ℝ) : ℝ :=
  traitPayoff x y - (traitPayoff x y + traitPayoff y x) / N

-- The derivative at `w = 0` of the fixation probability of one `x` mutant among `N - 1`
-- residents `y` in the Moran process whose fitnesses are `1 + w` times the average payoffs.
noncomputable def fixationSlope (N : ℕ) (x y : Fin 2 → ℝ) : ℝ :=
  deriv (fun w => fixation N (1 + w * traitPayoff x x) (1 + w * traitPayoff x y)
    (1 + w * traitPayoff y x) (1 + w * traitPayoff y y) 1 1) 0

-- Updating a coordinate of a trait.
private theorem update_zero (l s y : ℝ) : Function.update ![l, s] 0 y = ![y, s] := by
  ext i; fin_cases i <;> simp

private theorem update_one (l s y : ℝ) : Function.update ![l, s] 1 y = ![l, y] := by
  ext i; fin_cases i <;> simp

-- Equal baselines give the baseline payoff.
theorem traitPayoff_same {l a b : ℝ} (h : a * b ≠ 1) : traitPayoff ![l, a] ![l, b] = l := by
  have hd : 1 - a * b ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  simp only [traitPayoff, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_eq_iff hd]
  ring

-- Near a slope `s` with `s s ≠ 1`, payoffs at a common baseline do not depend on the slopes.
theorem eventually_traitPayoff_same {l s : ℝ} (hs : s * s ≠ 1) :
    ∀ᶠ y in 𝓝 s, traitPayoff ![l, y] ![l, s] = l ∧ traitPayoff ![l, s] ![l, y] = l ∧
      traitPayoff ![l, y] ![l, y] = l := by
  have c1 : ∀ᶠ y in 𝓝 s, y * s ≠ 1 :=
    (continuous_id.mul continuous_const).continuousAt.eventually_ne hs
  have c2 : ∀ᶠ y in 𝓝 s, s * y ≠ 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually_ne hs
  have c3 : ∀ᶠ y in 𝓝 s, y * y ≠ 1 :=
    (continuous_id.mul continuous_id).continuousAt.eventually_ne hs
  filter_upwards [c1, c2, c3] with y h1 h2 h3
  exact ⟨traitPayoff_same h1, traitPayoff_same h2, traitPayoff_same h3⟩

-- The derivative of the payoff in the focal player's baseline, at a common slope.
theorem hasDerivAt_traitPayoff_left (l y s : ℝ) :
    HasDerivAt (fun x => traitPayoff ![x, s] ![l, s]) ((1 - s) * s / (1 - s * s)) y := by
  have := (((hasDerivAt_id y).const_mul ((1 - s) * s)).add_const ((1 - s) * l)).div_const
    (1 - s * s)
  convert this using 1
  · ext x; simp [traitPayoff]
  · simp

-- The derivative of the payoff in the co-player's baseline, at a common slope.
theorem hasDerivAt_traitPayoff_right (l y s : ℝ) :
    HasDerivAt (fun x => traitPayoff ![l, s] ![x, s]) ((1 - s) / (1 - s * s)) y := by
  have := (((hasDerivAt_id y).const_mul (1 - s)).const_add ((1 - s) * s * l)).div_const
    (1 - s * s)
  convert this using 1
  · ext x; simp [traitPayoff]
  · simp

-- The payoff of a trait against itself is its baseline, so its derivative in the baseline is `1`.
theorem hasDerivAt_traitPayoff_self {s : ℝ} (hs : s * s ≠ 1) (y : ℝ) :
    HasDerivAt (fun x => traitPayoff ![x, s] ![x, s]) 1 y := by
  have : (fun x => traitPayoff ![x, s] ![x, s]) = id := by
    ext x; exact traitPayoff_same hs
  rw [this]
  exact hasDerivAt_id y

-- The weak-selection derivative of the fixation probability, from `hasDerivAt_fixation_weak`.
theorem fixationSlope_eq {N : ℕ} (hN : 2 ≤ N) (x y : Fin 2 → ℝ) :
    fixationSlope N x y =
      (N * (traitPayoff x x + 2 * traitPayoff x y - traitPayoff y x - 2 * traitPayoff y y) -
        (2 * traitPayoff x x + traitPayoff x y + traitPayoff y x - 4 * traitPayoff y y)) /
          (6 * N) :=
  (hasDerivAt_fixation_weak hN _ _ _ _).deriv

/-- For `N ≥ 2`, if `traitPayoff` at `(u x, u x)`, `(u x, v x)`, `(v x, u x)` and `(v x, v x)` has
derivatives `a`, `b`, `c` and `d` at `z`, then `fixationSlope N (u x) (v x)` has derivative
`(N (a + 2b - c - 2d) - (2a + b + c - 4d)) / (6N)` at `z` (differentiating `fixationSlope_eq`). -/
private theorem hasDerivAt_fixationSlope {N : ℕ} (hN : 2 ≤ N) {u v : ℝ → Fin 2 → ℝ}
    {a b c d z : ℝ} (ha : HasDerivAt (fun x => traitPayoff (u x) (u x)) a z)
    (hb : HasDerivAt (fun x => traitPayoff (u x) (v x)) b z)
    (hc : HasDerivAt (fun x => traitPayoff (v x) (u x)) c z)
    (hd : HasDerivAt (fun x => traitPayoff (v x) (v x)) d z) :
    HasDerivAt (fun x => fixationSlope N (u x) (v x))
      ((N * (a + 2 * b - c - 2 * d) - (2 * a + b + c - 4 * d)) / (6 * N)) z := by
  simp only [fixationSlope_eq hN]
  exact ((((ha.fun_add (hb.const_mul 2)).fun_sub hc).fun_sub
    (hd.const_mul 2)).const_mul (N : ℝ)).fun_sub
    ((((ha.const_mul 2).fun_add hb).fun_add hc).fun_sub (hd.const_mul 4)) |>.div_const
    (6 * (N : ℝ))

/-- **Selection gradients of payoff-linear strategies.** Write `A(l', s'; l, s)` for
`((1 - s') s l' + (1 - s) l) / (1 - s' s)`, the payoff of an `(l', s')`-strategy against an
`(l, s)`-strategy whenever `s' s ≠ 1`. The gradients below are taken at every resident trait
`(l, s)` with `-1 < s < 1`, in particular at every resident `(l, s)`-strategy with `-1 < s < 1`;
mutant traits `(l', s')` are compared with the resident's.

1. Infinite population: the selection gradient of the invasion fitness
   `A(l', s'; l, s) - A(l, s; l, s)` at the resident is `(s / (1 + s), 0)`; the partial
   derivatives exist, `l̇ = s / (1 + s)` and `ṡ = 0`.
2. Population of `N ≥ 2`: for the effective payoff
   `A(l', s'; l, s) - (A(l', s'; l, s) + A(l, s; l', s')) / N`, the selection gradient is
   `(((N - 1) s - 1) / ((1 + s) N), 0)`, again with existing partial derivatives.
3. Population of `N ≥ 2` in the Moran process with fitness `1 + w` times the average payoff, with
   the four payoffs between mutants and residents given by `A`: the fixation probability of a
   single mutant is differentiable in `w` at `0`, and the selection gradient of this derivative
   is `(((N - 1) s - 1) / (2 N (1 + s)), 0)`, half the gradient of item 2: its slope component is
   `0`, and its baseline component is `1 / (2 N)` times `((N - 1) s - 1) / (1 + s)`.

Source's version: the source states item 3's direction, citing Imhof and Nowak, as the gradient of
the effective payoff, Eqs. (10) and (11); the derivation from the Moran fixation probability and
its factor `1/2` are derived here.

Source: C. Hilbe, M. A. Nowak and A. Traulsen, "Adaptive dynamics of extortion and compliance",
PLoS ONE 8 (2013), e77886, Eqs. (8)–(11) (the published article, the version read). -/
theorem adaptiveDynamics_payoffLinear {l s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    (HasDerivAt (fun x => traitPayoff ![x, s] ![l, s]) (s / (1 + s)) l ∧
      HasDerivAt (fun y => traitPayoff ![l, y] ![l, s]) 0 s ∧
      selectionGradient traitPayoff ![l, s] = ![s / (1 + s), 0]) ∧
    ∀ N : ℕ, 2 ≤ N →
      (HasDerivAt (fun x => effectivePayoff N ![x, s] ![l, s])
          (((N - 1) * s - 1) / ((1 + s) * N)) l ∧
        HasDerivAt (fun y => effectivePayoff N ![l, y] ![l, s]) 0 s ∧
        selectionGradient (effectivePayoff N) ![l, s] =
          ![((N - 1) * s - 1) / ((1 + s) * N), 0]) ∧
      (∀ x y, HasDerivAt (fun w => fixation N (1 + w * traitPayoff x x)
          (1 + w * traitPayoff x y) (1 + w * traitPayoff y x) (1 + w * traitPayoff y y) 1 1)
          (fixationSlope N x y) 0) ∧
      (HasDerivAt (fun x => fixationSlope N ![x, s] ![l, s])
          (((N - 1) * s - 1) / (2 * N * (1 + s))) l ∧
        HasDerivAt (fun y => fixationSlope N ![l, y] ![l, s]) 0 s ∧
        selectionGradient (fixationSlope N) ![l, s] =
          ![((N - 1) * s - 1) / (2 * N * (1 + s)), 0]) := by
  obtain ⟨hs₀, hs₁⟩ := hs
  have h1s : 1 + s ≠ 0 := by linarith
  have h1s' : 1 - s ≠ 0 := by linarith
  have hss : s * s ≠ 1 := by nlinarith
  have hss' : 1 - s * s ≠ 0 := sub_ne_zero.mpr (Ne.symm hss)
  have ev := eventually_traitPayoff_same (l := l) hss
  -- slope derivatives vanish
  have dA : HasDerivAt (fun y => traitPayoff ![l, y] ![l, s]) 0 s :=
    (hasDerivAt_const s l).congr_of_eventuallyEq (ev.mono fun y h => h.1)
  have dC : HasDerivAt (fun y => traitPayoff ![l, s] ![l, y]) 0 s :=
    (hasDerivAt_const s l).congr_of_eventuallyEq (ev.mono fun y h => h.2.1)
  have dS : HasDerivAt (fun y => traitPayoff ![l, y] ![l, y]) 0 s :=
    (hasDerivAt_const s l).congr_of_eventuallyEq (ev.mono fun y h => h.2.2)
  have dB := hasDerivAt_traitPayoff_left l l s
  have dR := hasDerivAt_traitPayoff_right l l s
  have hb : (1 - s) * s / (1 - s * s) = s / (1 + s) := by
    rw [div_eq_div_iff hss' h1s]; ring
  have hc : (1 - s) / (1 - s * s) = 1 / (1 + s) := by
    rw [div_eq_div_iff hss' h1s]; ring
  rw [hb] at dB
  rw [hc] at dR
  have grad : ∀ (A : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (g₀ g₁ : ℝ),
      HasDerivAt (fun x => A ![x, s] ![l, s]) g₀ l →
      HasDerivAt (fun y => A ![l, y] ![l, s]) g₁ s →
      selectionGradient A ![l, s] = ![g₀, g₁] := by
    intro A g₀ g₁ h₀ h₁
    ext k
    fin_cases k
    · simpa [selectionGradient_apply, update_zero] using h₀.deriv
    · simpa [selectionGradient_apply, update_one] using h₁.deriv
  refine ⟨⟨dB, dA, grad _ _ _ dB dA⟩, fun N hN => ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  -- effective payoff
  have eB : HasDerivAt (fun x => effectivePayoff N ![x, s] ![l, s])
      (((N - 1) * s - 1) / ((1 + s) * N)) l :=
    (dB.fun_sub ((dB.fun_add dR).div_const (N : ℝ))).congr_deriv (by field_simp; ring)
  have eA : HasDerivAt (fun y => effectivePayoff N ![l, y] ![l, s]) 0 s :=
    (dA.fun_sub ((dA.fun_add dC).div_const (N : ℝ))).congr_deriv (by simp)
  -- fixation probability
  have hfix : ∀ x y, HasDerivAt (fun w => fixation N (1 + w * traitPayoff x x)
      (1 + w * traitPayoff x y) (1 + w * traitPayoff y x) (1 + w * traitPayoff y y) 1 1)
      (fixationSlope N x y) 0 := fun x y => by
    rw [fixationSlope_eq hN]
    exact hasDerivAt_fixation_weak hN _ _ _ _
  have fB : HasDerivAt (fun x => fixationSlope N ![x, s] ![l, s])
      (((N - 1) * s - 1) / (2 * N * (1 + s))) l :=
    (hasDerivAt_fixationSlope hN (hasDerivAt_traitPayoff_self hss l) dB dR
      (hasDerivAt_const l _)).congr_deriv (by field_simp; ring)
  have fA : HasDerivAt (fun y => fixationSlope N ![l, y] ![l, s]) 0 s :=
    (hasDerivAt_fixationSlope hN dS dA dC (hasDerivAt_const s _)).congr_deriv (by simp)
  exact ⟨⟨eB, eA, grad _ _ _ eB eA⟩, hfix, ⟨fB, fA, grad _ _ _ fB fA⟩⟩

/-- **Fate of payoff-linear populations under adaptive dynamics.**

1. Infinite population: let `t ↦ (l(t), s(t))` follow the selection gradient of the invasion
   fitness at every time, with `-1 < s(t) < 1`. Then the slope is constant and the baseline moves
   at constant speed, `l(t) = l(0) + t s(0) / (1 + s(0))`. If `s(0) > 0` and `l(0) ≤ R`, the
   baseline reaches `R`, the edge of compliers, at a time `t ≥ 0`; if `s(0) < 0` and `l(0) ≥ P`,
   it reaches `P`, the lowest baseline, at a time `t ≥ 0`.
2. Population of `N ≥ 2`, with `-1 < s < 1`: the rate `((N - 1) s - 1) / ((1 + s) N)` of the
   effective payoff is positive exactly when `s > 1 / (N - 1)` and negative exactly when
   `s < 1 / (N - 1)`; for `N = 2` it is negative.
3. For an extortioner's slope `0 < s < 1`, with extortion factor `χ = 1 / s`, the rate is
   negative exactly when `χ > N - 1`.

Source: C. Hilbe, M. A. Nowak and A. Traulsen, "Adaptive dynamics of extortion and compliance",
PLoS ONE 8 (2013), e77886, the discussion of Eqs. (9) and (11) and Fig. 2 (the published article,
the version read). -/
theorem adaptiveDynamics_payoffLinear_fate {R P : ℝ} :
    (∀ (L σ : ℝ → ℝ), (∀ t, σ t ∈ Ioo (-1 : ℝ) 1) →
      (∀ t, HasDerivAt L (selectionGradient traitPayoff ![L t, σ t] 0) t) →
      (∀ t, HasDerivAt σ (selectionGradient traitPayoff ![L t, σ t] 1) t) →
      (∀ t, σ t = σ 0) ∧ (∀ t, L t = L 0 + t * (σ 0 / (1 + σ 0))) ∧
      (0 < σ 0 → L 0 ≤ R → ∃ t, 0 ≤ t ∧ L t = R) ∧
      (σ 0 < 0 → P ≤ L 0 → ∃ t, 0 ≤ t ∧ L t = P)) ∧
    (∀ (N : ℕ) (s : ℝ), 2 ≤ N → s ∈ Ioo (-1 : ℝ) 1 →
      (0 < ((N - 1) * s - 1) / ((1 + s) * N) ↔ 1 / (N - 1) < s) ∧
      (((N - 1) * s - 1) / ((1 + s) * N) < 0 ↔ s < 1 / (N - 1)) ∧
      (N = 2 → ((N - 1) * s - 1) / ((1 + s) * N) < 0) ∧
      (0 < s → (((N - 1) * s - 1) / ((1 + s) * N) < 0 ↔ (N : ℝ) - 1 < 1 / s))) := by
  refine ⟨fun L σ hσ hL hS => ?_, fun N s hN hs => ?_⟩
  · have g := fun t => (adaptiveDynamics_payoffLinear (l := L t) (hσ t)).1.2.2
    have hS' : ∀ t, HasDerivAt σ 0 t := fun t => by
      simpa [g t] using hS t
    have hconst : ∀ t, σ t = σ 0 := fun t =>
      is_const_of_deriv_eq_zero (fun t => (hS' t).differentiableAt) (fun t => (hS' t).deriv) t 0
    have hL' : ∀ t, HasDerivAt L (σ 0 / (1 + σ 0)) t := fun t => by
      have h := hL t
      rw [g t] at h
      simpa [hconst t] using h
    have hlin : ∀ t, L t = L 0 + t * (σ 0 / (1 + σ 0)) := by
      intro t
      have hd : ∀ u, HasDerivAt (fun u => L u - u * (σ 0 / (1 + σ 0))) 0 u := fun u => by
        simpa using (hL' u).fun_sub ((hasDerivAt_id' u).mul_const (σ 0 / (1 + σ 0)))
      have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
        (fun u => (hd u).deriv) t 0
      simp at this
      linarith
    obtain ⟨h0, h1⟩ := hσ 0
    have hpos : 0 < 1 + σ 0 := by linarith
    refine ⟨hconst, hlin, fun hσ0 hR => ⟨(R - L 0) * (1 + σ 0) / σ 0, ?_, ?_⟩,
      fun hσ0 hP => ⟨(L 0 - P) * (1 + σ 0) / -σ 0, ?_, ?_⟩⟩
    · positivity
    · have := hσ0.ne'
      rw [hlin]; field_simp; ring
    · have : 0 < -σ 0 := by linarith
      positivity
    · have := hσ0.ne
      rw [hlin]; field_simp; ring
  · obtain ⟨hs₀, hs₁⟩ := hs
    have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hden : 0 < (1 + s) * N := by
      have : (0 : ℝ) < N := by positivity
      have : 0 < 1 + s := by linarith
      positivity
    have hN1p : 0 < (N : ℝ) - 1 := by linarith
    have key1 : 0 < ((N - 1) * s - 1) / ((1 + s) * N) ↔ 1 / (N - 1) < s := by
      rw [div_pos_iff_of_pos_right hden, div_lt_iff₀ hN1p]
      constructor <;> intro h <;> linarith
    have key2 : ((N - 1) * s - 1) / ((1 + s) * N) < 0 ↔ s < 1 / (N - 1) := by
      rw [div_neg_iff, lt_div_iff₀ hN1p]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact absurd h (not_lt.mpr hden.le)
        · linarith
      · intro h
        exact Or.inr ⟨by linarith, hden⟩
    refine ⟨key1, key2, fun h2 => ?_, fun hs0 => ?_⟩
    · subst h2
      rw [key2]
      norm_num
      linarith
    · rw [key2, lt_div_iff₀ hs0, lt_div_iff₀ hN1p]
      constructor <;> intro h <;> nlinarith

end Domains.Biology.Ecology.PayoffLinearAdaptiveDynamics
