/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Recursive equilibrium in stochastic overlapping-generations economies

In Citanna and Siconolfi's stochastic overlapping-generations economy, finitely many individuals
are born in each period and live for finitely many periods, an exogenous shock follows a Markov
chain, and each period has spot markets for finitely many goods and markets for as many one-period
securities as there are shocks. A recursive equilibrium describes the economy by a state, the
current shock and the distribution of financial wealth across individuals and ages, a fixed
transition that gives the next state for each next shock, and the prices, consumptions, portfolios
and marginal utilities at each state, such that the first-order conditions of every individual,
the budget constraints and market clearing hold at every state.
`IsRecursiveEquilibrium` gives these conditions, with their specification, for given economy
data and candidate equilibrium data.

## Main definitions

* `StochasticOLGEconomy`, `RecursiveEquilibriumData` and `RecursiveEquilibriumConditions`: the
  economy, the state space, transition and endogenous variables of a candidate equilibrium, and the
  conditions of a recursive equilibrium.
* `IsRecursiveEquilibrium E D`: the recursive-equilibrium property of the data `D` for the economy
  `E`, with its specification.

## References

* [A. Citanna and P. Siconolfi, *Recursive equilibrium in stochastic overlapping-generations
  economies* (§2; §3, the definition on p. 316)][citanna2010recursive]
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace WantedExt.Economics.StochasticOLGRecursiveEquilibriumWanted

-- The data of a stochastic overlapping-generations economy. It has no docstring, and so no page of
-- its own: the docstring of `IsRecursiveEquilibrium` states it.
@[nolint docBlame]
structure StochasticOLGEconomy where
  S : ℕ
  H : ℕ
  G : ℕ
  C : ℕ
  hS : 1 < S
  hH : 0 < H
  hG : 1 ≤ G
  hC : 1 ≤ C
  transProb : Matrix (Fin S) (Fin S) ℝ
  transProb_nonneg : ∀ s s', 0 ≤ transProb s s'
  transProb_stoch : ∀ s, ∑ s' : Fin S, transProb s s' = 1
  initShock : Fin S
  disc : ℝ
  hdisc_pos : 0 < disc
  hdisc_le : disc ≤ 1
  util : Fin H → (Fin C → ℝ) → ℝ
  util_smooth : ∀ h : Fin H, ContDiffOn ℝ 2 (util h) {x : Fin C → ℝ | ∀ i, 0 < x i}
  util_increasing : ∀ (h : Fin H) (x : Fin C → ℝ), (∀ i, 0 < x i) →
    ∀ i : Fin C, 0 < fderiv ℝ (util h) x (Pi.single i 1)
  util_strictConcave : ∀ h : Fin H,
    StrictConcaveOn ℝ {x : Fin C → ℝ | ∀ i, 0 < x i} (util h)
  util_negHess : ∀ (h : Fin H) (x : Fin C → ℝ), (∀ i, 0 < x i) →
    ∀ v : Fin C → ℝ, v ≠ 0 → fderiv ℝ (fun y => fderiv ℝ (util h) y) x v v < 0
  util_inada : ∀ (h : Fin H) (i : Fin C) (x : ℕ → Fin C → ℝ),
    (∀ n j, 0 < x n j) → Tendsto (fun n => x n i) atTop (nhds (0 : ℝ)) →
    Tendsto (fun n => ‖fderiv ℝ (util h) (x n)‖) atTop atTop
  endow : Fin H → Fin (G + 1) → Fin S → Fin C → ℝ
  endow_pos : ∀ (h : Fin H) (a : Fin (G + 1)) (s : Fin S) (i : Fin C),
    0 < endow h a s i
  payoff : Matrix (Fin S) (Fin S) ℝ
  payoff_fullrank : IsUnit payoff.det

-- The data fields of `StochasticOLGEconomy` have no docstrings either, for the same reason.
attribute [nolint docBlame] StochasticOLGEconomy.S StochasticOLGEconomy.H StochasticOLGEconomy.G
  StochasticOLGEconomy.C StochasticOLGEconomy.transProb StochasticOLGEconomy.initShock
  StochasticOLGEconomy.disc StochasticOLGEconomy.util StochasticOLGEconomy.endow
  StochasticOLGEconomy.payoff

-- The state space, transition and endogenous variables of a candidate recursive equilibrium, for
-- the same reason without a docstring.
@[nolint docBlame]
structure RecursiveEquilibriumData (E : StochasticOLGEconomy) where
  Z : Type
  shock : Z → Fin E.S
  wealth : Z → Fin E.H → Fin (E.G + 1) → ℝ
  cons : Z → Fin E.H → Fin (E.G + 1) → Fin E.C → ℝ
  port : Z → Fin E.H → Fin (E.G + 1) → Fin E.S → ℝ
  marg : Z → Fin E.H → Fin (E.G + 1) → ℝ
  spot : Z → Fin E.C → ℝ
  sec : Z → Fin E.S → ℝ
  trans : Z → Fin E.S → Z
  init : Z
  initWealth : Fin E.H → Fin (E.G + 1) → ℝ

-- The fields of `RecursiveEquilibriumData` have no docstrings either, for the same reason.
attribute [nolint docBlame] RecursiveEquilibriumData.Z RecursiveEquilibriumData.shock
  RecursiveEquilibriumData.wealth RecursiveEquilibriumData.cons RecursiveEquilibriumData.port
  RecursiveEquilibriumData.marg RecursiveEquilibriumData.spot RecursiveEquilibriumData.sec
  RecursiveEquilibriumData.trans RecursiveEquilibriumData.init RecursiveEquilibriumData.initWealth

-- The conditions of a recursive equilibrium, for the same reason without a docstring.
@[nolint docBlame]
structure RecursiveEquilibriumConditions (E : StochasticOLGEconomy)
    (D : RecursiveEquilibriumData E) : Prop where
  spot_pos : ∀ (z : D.Z) (i : Fin E.C), 0 < D.spot z i
  spot_norm : ∀ z : D.Z, D.spot z ⟨0, E.hC⟩ = 1
  cons_pos : ∀ (z : D.Z) (h : Fin E.H) (a : Fin (E.G + 1)) (i : Fin E.C),
    0 < D.cons z h a i
  foc_cons : ∀ (z : D.Z) (h : Fin E.H) (a : Fin (E.G + 1)) (i : Fin E.C),
    fderiv ℝ (E.util h) (D.cons z h a) (Pi.single i 1) = D.marg z h a * D.spot z i
  foc_sec : ∀ (z : D.Z) (h : Fin E.H) (a : Fin (E.G + 1)) (ha : a.val < E.G)
    (j : Fin E.S),
    D.marg z h a * D.sec z j = E.disc * ∑ s' : Fin E.S,
      E.transProb (D.shock z) s' *
        (D.marg (D.trans z s') h ⟨a.val + 1, Nat.add_lt_add_right ha 1⟩ *
          E.payoff s' j)
  budget : ∀ (z : D.Z) (h : Fin E.H) (a : Fin (E.G + 1)),
    (∑ i : Fin E.C, D.spot z i * (D.cons z h a i - E.endow h a (D.shock z) i)) +
      (∑ j : Fin E.S, D.sec z j * D.port z h a j) = D.wealth z h a
  clear_goods : ∀ (z : D.Z) (i : Fin E.C),
    (∑ h : Fin E.H, ∑ a : Fin (E.G + 1),
      (D.cons z h a i - E.endow h a (D.shock z) i)) = 0
  clear_sec : ∀ (z : D.Z) (j : Fin E.S),
    (∑ h : Fin E.H, ∑ a : Fin (E.G + 1), D.port z h a j) = 0
  port_old : ∀ (z : D.Z) (h : Fin E.H) (a : Fin (E.G + 1)),
    a.val = E.G → D.port z h a = 0
  wealth_newborn : ∀ (z : D.Z) (h : Fin E.H) (a : Fin (E.G + 1)),
    a.val = 0 → D.wealth z h a = 0
  wealth_consistent : ∀ (z : D.Z) (h : Fin E.H) (a' : Fin (E.G + 1))
    (s' : Fin E.S), a'.val ≠ 0 →
    D.wealth (D.trans z s') h a' = ∑ j : Fin E.S,
      E.payoff s' j * D.port z h ⟨a'.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a'.isLt⟩ j
  shock_trans : ∀ (z : D.Z) (s' : Fin E.S), D.shock (D.trans z s') = s'
  init_shock : D.shock D.init = E.initShock
  init_wealth : D.wealth D.init = D.initWealth
  markov : ∀ (z z' : D.Z), D.shock z = D.shock z' →
    D.wealth z = D.wealth z' → D.trans z = D.trans z'

/-- **Recursive equilibrium of a stochastic overlapping-generations economy.**

Time is `t = 0, 1, 2, …` with `S > 1` states per period following a time-homogeneous
first-order Markov chain with `S × S` transition matrix `π` (nonnegative entries, rows
summing to one) and a given initial state. Each period `H ≥ 1` individuals enter; each
individual `h` lives `G + 1 ≥ 2` periods (ages `a = 0, …, G`). There are `C ≥ 1`
commodities consumed in bundles `x ∈ ℝ^C_{++}`. Individual `h` has discounted,
time-separable expected utility with discount factor `δ ∈ (0, 1]` and an age-, time- and
state-invariant Bernoulli utility `u^h : ℝ^C_{++} → ℝ` that is twice continuously
differentiable, differentiably strictly increasing (every partial derivative positive),
strictly concave with negative definite Hessian, and satisfies the Inada condition
`‖Du^h(x)‖ → ∞` as any coordinate of `x` tends to `0`. Endowments `e^{ha}_s ∈ ℝ^C_{++}`
depend on the current state `s` only.

Each period there are competitive spot markets with prices `p ≫ 0` normalized by `p₁ = 1`,
and markets for `S` one-period securities in zero net supply with prices `q` and payoffs
`d_s` in the first commodity forming a full-rank `S × S` matrix `D`. Write `ψ = (p, q)`.
Portfolios are `θ^{ha} ∈ ℝ^S` with `θ^{hG} = 0`; financial wealth is
`w^{ha} = d · θ^{h(a-1)}` (with `w^{h0} = 0`); `λ^{ha}` is the marginal utility of income.

A state `z` records the current shock `s`, the wealth distribution `(w^{ha})`, and the
endogenous variables `(x, θ, λ, p, q)`; the deterministic transition `T` gives the next
state for each next shock, with the successor state's recorded shock equal to the supplied
next shock. A designated initial state `z₀` carries the given initial condition: its
recorded shock is the given initial state and its wealth is the given initial wealth
distribution (so `Z` is nonempty). `IsRecursiveEquilibrium E D` holds iff at every state:

- (spot prices) `p ≫ 0` and `p₁ = 1`; consumptions satisfy `x^{ha} ≫ 0`;
- (optimality) `Du^h(x^{ha}) − λ^{ha} p = 0` for all `a`;
  `−λ^{ha} q + δ Σ_{s'} π(s, s') λ^{h(a+1)}(T z s') d_{s'} = 0` for `a < G`;
  `ψ · (x^{ha} − e^{ha}_s, θ^{ha}) = w^{ha}` for all `a`;
- (market clearing) `Σ_{h,a} (x^{ha} − e^{ha}_s, θ^{ha}) = 0`;
- (wealth) `θ^{hG} = 0`, `w^{h0} = 0`, and wealth consistency
  `w^{ha'}(T z s') = d_{s'} · θ^{h(a'−1)}` for `a' ≠ 0`;
- (transition) `shock (T z s') = s'` for every state `z` and next shock `s'`;
- (initial) `shock z₀` is the given initial state and `wealth z₀` is the given initial
  wealth distribution;
- (Markov) `T z = T z'` whenever `z` and `z'` have the same current shock and the same
  wealth distribution.

The recursive sum `Σ_{s'} π(s, s') …` is the conditional expectation `E_t`, justified
because the successor state's recorded shock is the realized next shock; the conditions
at every state are the competitive-equilibrium conditions (optimality and market clearing)
along every history generated by iterating `T` from `z₀`, hence almost surely at every
`t`. The transition is a fixed map, so the equilibrium is stationary and time-homogeneous,
and its endogenous state is the wealth distribution alone. The bound `H ≥ 1` is an added
nondegeneracy convention (so `Fin H` is nonempty); the stochastic restriction on `π`
formalizes the transition matrix.

Source: A. Citanna and P. Siconolfi, "Recursive equilibrium in stochastic
overlapping-generations economies", Econometrica 78(1):309–347, 2010,
https://doi.org/10.3982/ECTA7219, Sections 2–3, Definition p. 316. -/
def IsRecursiveEquilibrium (E : StochasticOLGEconomy)
    (D : RecursiveEquilibriumData E) :
    {P : Prop // P ↔ RecursiveEquilibriumConditions E D} :=
  ⟨RecursiveEquilibriumConditions E D, Iff.rfl⟩

end WantedExt.Economics.StochasticOLGRecursiveEquilibriumWanted
