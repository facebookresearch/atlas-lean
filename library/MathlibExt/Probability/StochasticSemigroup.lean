/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Asymptotic stability of stochastic semigroups on $L^1$

A common limiting density is the unique invariant density. Sweeping from a set is then
equivalent to that set having zero mass under the limiting density. These facts hold for
arbitrary reference measures, in particular for σ-finite ones.

The definitions follow the stochastic semigroup conventions of the ATLAS page
*Asymptotic stability of switching PDMPs via partially integral stochastic semigroups*.
The results below are derived here.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped NNReal

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- A probability density with respect to $μ$ is an almost everywhere nonnegative member
of real $L^1(μ)$ of norm one. -/
def StochasticSemigroup.IsDensity (f : Lp ℝ 1 μ) : Prop :=
  0 ≤ f ∧ ‖f‖ = 1

/-- A stochastic semigroup on real $L^1(μ)$ consists of bounded linear operators $P(t)$
for nonnegative real times, preserving probability densities. The operator at zero is the
identity, $P(s+t)=P(s)P(t)$, and each orbit is continuous in the $L^1$ norm. -/
structure StochasticSemigroup (μ : Measure E) where
  /-- Evolution for time $t$. -/
  op : ℝ≥0 → Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ
  /-- Evolution starts at the initial function. -/
  op_zero : ∀ f, op 0 f = f
  /-- Evolution over two successive intervals. -/
  op_add : ∀ s t f, op (s + t) f = op s (op t f)
  /-- Strong continuity in time. -/
  continuous_orbit : ∀ f, Continuous fun t => op t f
  /-- Each operator sends densities to densities. -/
  map_density : ∀ t ⦃f⦄, StochasticSemigroup.IsDensity f → StochasticSemigroup.IsDensity (op t f)

namespace StochasticSemigroup

variable (P : StochasticSemigroup μ) (g : Lp ℝ 1 μ)

/-- An invariant density is a probability density fixed by $P(t)$ for every $t ≥ 0$. -/
def IsInvariantDensity : Prop :=
  IsDensity g ∧ ∀ t, P.op t g = g

/-- The probability density $g$ attracts all densities if $P(t)f$ converges to $g$ in
$L^1(μ)$ as $t$ tends to infinity for every probability density $f$. -/
def Attracts : Prop :=
  IsDensity g ∧ ∀ ⦃f⦄, IsDensity f → Tendsto (fun t => P.op t f) atTop (𝓝 g)

/-- Asymptotic stability means that one probability density attracts all initial
probability densities in the $L^1(μ)$ norm. -/
def IsAsymptoticallyStable : Prop :=
  ∃ g, P.Attracts g

/-- Sweeping from $B$ means that for every initial probability density $f$ the integral
of $P(t)f$ over $B$ tends to zero as $t$ tends to infinity. Integrals use the restriction
of $μ$ to $B$. -/
def IsSweeping (B : Set E) : Prop :=
  ∀ ⦃f⦄, IsDensity f → Tendsto (fun t => ∫ x in B, P.op t f x ∂μ) atTop (𝓝 0)

variable {P g}

/-- The integral of a probability density over the whole space is one. -/
theorem IsDensity.integral_eq_one (hg : IsDensity g) : (∫ x, g x ∂μ) = 1 := by
  rw [← hg.2, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [(Lp.coeFn_nonneg g).mpr hg.1] with x hx using (Real.norm_of_nonneg hx).symm

/-- A density attracting all probability densities is invariant under the semigroup. -/
theorem Attracts.isInvariantDensity (hg : P.Attracts g) : P.IsInvariantDensity g := by
  refine ⟨hg.1, fun s => ?_⟩
  have h := ((P.op s).continuous.tendsto g).comp (hg.2 hg.1)
  apply tendsto_nhds_unique h
  simpa only [Function.comp_def, ← P.op_add, add_comm s] using hg.2 (P.map_density s hg.1)

/-- An asymptotically stable stochastic semigroup has exactly one invariant density. -/
theorem IsAsymptoticallyStable.existsUnique_isInvariantDensity (h : P.IsAsymptoticallyStable) :
    ∃! g, P.IsInvariantDensity g := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, hg.isInvariantDensity, fun f hf => ?_⟩
  have hlim := hg.2 hf.1
  simp only [hf.2] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- When $g$ attracts all densities, the mass of any set $B$ tends to its mass under $g$
for every initial probability density $f$. -/
theorem Attracts.tendsto_setIntegral (hg : P.Attracts g) {f : Lp ℝ 1 μ} (hf : IsDensity f)
    (B : Set E) : Tendsto (fun t => ∫ x in B, P.op t f x ∂μ) atTop (𝓝 (∫ x in B, g x ∂μ)) :=
  ((continuous_setIntegral (μ := μ) (E := ℝ) B).tendsto g).comp (hg.2 hf)

/-- For a density $g$ attracting all densities, sweeping from $B$ is equivalent to
$\int_B g\,dμ = 0$. -/
theorem Attracts.isSweeping_iff (hg : P.Attracts g) (B : Set E) :
    P.IsSweeping B ↔ (∫ x in B, g x ∂μ) = 0 := by
  constructor
  · exact fun h => tendsto_nhds_unique (hg.tendsto_setIntegral hg.1 B) (h hg.1)
  · intro h f hf
    exact h ▸ hg.tendsto_setIntegral hf B

/-- A stochastic semigroup cannot sweep from a set of positive mass under its common
limiting density. -/
theorem Attracts.not_isSweeping (hg : P.Attracts g) {B : Set E} (hB : 0 < ∫ x in B, g x ∂μ) :
    ¬ P.IsSweeping B :=
  fun h => hB.ne' ((hg.isSweeping_iff B).mp h)

end StochasticSemigroup

end ProbabilityTheory
