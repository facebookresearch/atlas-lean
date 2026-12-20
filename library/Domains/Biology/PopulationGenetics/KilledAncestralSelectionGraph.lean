/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNLLN
public import Domains.Biology.PopulationGenetics.MutationSelectionInteraction
public import MathlibExt.Probability.BranchingProcess.KilledLinearBirthDeath

import Mathlib.Tactic
import MathlibExt.Analysis.ODE.ScalarAutonomous

/-!
# Killed ancestral selection graph duality for the mutation–selection equation

In the two-type haploid Moran model of size `N`, type-`0` (fit) individuals reproduce at rate
`1 + s` and type-`1` (unfit) individuals at rate `1`, the offspring replacing an individual chosen
uniformly; every individual mutates at rate `u > 0`, to type `i` with probability `ν_i`
(`ν₀ + ν₁ = 1`). Without rescaling parameters or time, when the initial type-`1` frequencies
converge in probability to `y(0)`, the type-`1` frequency converges as `N → ∞`, uniformly on
compacts in probability, to the solution of the **mutation–selection equation** (Baake, Cordero
and Hummel 2018, eq. (2.1); `tendsto_moran`)

  `y' = -s y (1 - y) - u ν₀ y + u ν₁ (1 - y)`,

the case `γ = 0` of `MutationSelectionInteraction.field s γ u ν₀`. Its right-hand side is the
Riccati field `s y² - (s + u) y + u ν₁` (`field_eq_riccati`), and its equilibrium
`ȳ = (1 + u/s - √((1 - u/s)² + 4 ν₀ u/s)) / 2` for `s > 0`, `ȳ = ν₁` for `s = 0` (`equilibrium`,
eq. (2.3)) is stable in `[0, 1]` (`stable_equilibrium`).

The **killed ancestral selection graph** (Definition 1) starts with one line for each of `n`
sampled individuals; every line branches at rate `s`, is pruned at rate `u ν₁`, and at rate
`u ν₀` per line the whole process is sent to a cemetery state `Δ`. Its line count `R` is the
linear birth–death process with killing of
`MathlibExt.Probability.KilledLinearBirthDeath` with birth rate `s`, death rate `u ν₁` and killing
rate `u ν₀` (eq. (4.1)), described by the forward equations of its laws `p t m = P(R_t = m)`
(`IsLineCountLaw`); the cemetery carries the mass `1 - ∑ m, p t m`. With `y₀^Δ = 0`, the
duality `y(t; y₀)^n = E[y₀^{R_t} | R_0 = n]` (Theorem 2; `IsLineCountLaw.hasSum_pow`) identifies
the solution of the mutation–selection equation, and its equilibrium `ȳ`, with the line count
(`duality_and_absorption`).

## Main definitions

* `equilibrium s u ν₀`: the stable equilibrium `ȳ`.
* `IsLineCountLaw s u ν₀ n p`: `p` is the law of the line count of the killed ancestral
  selection graph started from `n` lines.
* `moranNetwork`, `moranRate`, `moranModel`: the Moran model as a stochastic reaction network.

## Main results

* `duality_and_absorption`: for `s ≥ 0`, `u > 0` and `ν₀ ∈ [0, 1]`, the Moran limit, the
  equilibrium and its stability, the existence and uniqueness of the laws of the line count, the
  duality, the martingale identity, the identity `ȳ = P(lim R_r = 0 | R_0 = 1)` and the four
  absorption cases (the source's Section 2, Theorem 2, Corollaries 4 and 6 and Lemma 5).

## Conventions

Time is measured in units of the neutral reproduction rate `1`, and `s` and `u` are rates per
individual per unit time, not the diffusion-scaled `σ = 2Ns` and `θ = 4Nu` of
`Domains/Biology/README.md`. The line count is described by the forward equations of its
one-dimensional laws, as in `MathlibExt.Probability.KilledLinearBirthDeath`; its path is not
constructed, so the statements about it are statements about these laws. As `0` and `Δ` are
absorbing, `P(R_r = 0)` is the probability of absorption in `0` by time `r`, and
`P(R_r ∈ {0, Δ})` that of absorption in `{0, Δ}`. "Stable in `[0, 1]`" means, as in
`MutationSelectionInteraction`, Lyapunov stable and attracting every solution that starts in
`[0, 1]` close enough, for the notions of `MathlibExt.Dynamics.EquilibriumStability`. The Moran
model is the stochastic reaction network `moranModel` in Kurtz's random time-change
representation (`StochasticCRNLLN.IsChainPath`), whose law of large numbers is
`StochasticCRNLLN.tendsto_measure_deviation_massAction`.

## References

* E. Baake, F. Cordero and S. Hummel, *A probabilistic view on the deterministic
  mutation–selection equation: dynamics, equilibria, and ancestry via individual lines of descent*,
  J. Math. Biol. 77 (2018), 795–820, doi:10.1007/s00285-018-1228-8. Numbering as in
  arXiv:1710.04573v2: Section 2 with eqs. (2.1) and (2.3), Section 4 with Definition 1, eq. (4.1),
  Theorem 2, Corollary 4, Lemma 5, Corollary 6 and Proposition 7.
* T. G. Kurtz, *Solutions of ordinary differential equations as limits of pure jump Markov
  processes*, J. Appl. Probab. 7 (1970), 49–58, Theorem 3.1 (the Moran limit, as the source cites
  it).
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
open MathlibExt.Dynamics.EquilibriumStability MathlibExt.Analysis.ODE
open Domains.Biology.PopulationGenetics.MutationSelectionInteraction
open MathlibExt.Probability.KilledLinearBirthDeath
open MathlibExt.Biology.Dynamics.StochasticCRNLLN MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

namespace Domains.Biology.PopulationGenetics.KilledAncestralSelectionGraph

universe v

/-- The equilibrium `ȳ` of the mutation–selection equation of Baake, Cordero and Hummel (2018,
eq. (2.3)) for the selection rate `s`, the mutation rate `u` and the probability `ν₀` that a
mutation produces type `0`: `ȳ = (1 + u/s - √((1 - u/s)² + 4 ν₀ u/s)) / 2` for `s ≠ 0`, and
`ȳ = ν₁ = 1 - ν₀` for `s = 0`. For `s ≥ 0`, `u > 0` and `ν₀ ∈ [0, 1]` it lies in `[0, 1]`, is a
zero of the right-hand side `MutationSelectionInteraction.field s 0 u ν₀` of the equation and is
stable in `[0, 1]` (`equilibrium_mem_Icc`, `field_equilibrium`, `stable_equilibrium`). -/
noncomputable def equilibrium (s u ν₀ : ℝ) : ℝ :=
  if s = 0 then 1 - ν₀ else (1 + u / s - √((1 - u / s) ^ 2 + 4 * ν₀ * (u / s))) / 2

/-- **The law of the line count of the killed ancestral selection graph** (Baake, Cordero and
Hummel 2018, Definition 1 and eq. (4.1)) for the selection rate `s`, the mutation rate `u` and the
probability `ν₀` that a mutation produces type `0` (`ν₁ = 1 - ν₀`), started from `n` lines: every
line branches at rate `s`, is pruned at rate `u ν₁`, and at rate `u ν₀` per line the process is
sent to the cemetery `Δ`, so that the line count `R` jumps from `k` to `k + 1` at rate `k s`, to
`k - 1` at rate `k u ν₁` and to `Δ` at rate `k u ν₀`. The family `p t m`, `m ∈ ℕ`, is a law of
`R_t` given `R_0 = n` when it solves the forward equations of this chain with values in `[0, 1]`
(`MathlibExt.Probability.KilledLinearBirthDeath.IsForwardSolution` with birth rate `s`, death rate
`u ν₁` and killing rate `u ν₀`); the cemetery carries the mass `1 - ∑ m, p t m`. For `s ≥ 0`,
`u ≥ 0` and `ν₀ ∈ [0, 1]` such a family exists for each `n`, and two of them agree at every time
`t ≥ 0` (`MathlibExt.Probability.KilledLinearBirthDeath.exists_isForwardSolution`,
`MathlibExt.Probability.KilledLinearBirthDeath.IsForwardSolution.eq`). -/
def IsLineCountLaw (s u ν₀ : ℝ) (n : ℕ) (p : ℝ → ℕ → ℝ) : Prop :=
  IsForwardSolution s (u * (1 - ν₀)) (u * ν₀) n p

/-- The two-type Moran model as a reaction network on the species `0` (the number of fit
individuals) and `1` (the number of unfit individuals), with four events: `0 + 1 → 1 + 1` (an
offspring of type `1` replaces an individual of type `0`), `0 + 1 → 0 + 0` (an offspring of type
`0` replaces an individual of type `1`), `0 → 1` and `1 → 0` (mutations that change the type). -/
def moranNetwork : ReactionNetwork (Fin 2) (Fin 4) where
  src := ![![1, 1], ![1, 1], ![1, 0], ![0, 1]]
  prod := ![![0, 2], ![2, 0], ![0, 1], ![1, 0]]

/-- The rate constants `1`, `1 + s`, `u ν₁` and `u ν₀` of the four events of `moranNetwork`,
for the selection rate `s`, the mutation rate `u` and the probability `ν₀` that a mutation produces
type `0` (`ν₁ = 1 - ν₀`). -/
def moranRate (s u ν₀ : ℝ) : Fin 4 → ℝ := ![1, 1 + s, u * (1 - ν₀), u * ν₀]

variable {s u ν₀ : ℝ}

-- The rate constants are nonnegative for `s, u ≥ 0` and `ν₀ ∈ [0, 1]`.
theorem moranRate_nonneg (hs : 0 ≤ s) (hu : 0 ≤ u) (hν₀ : ν₀ ∈ Icc (0 : ℝ) 1) :
    ∀ r, 0 ≤ moranRate s u ν₀ r := by
  have h0 : (0 : ℝ) ≤ 1 + s := by linarith
  have h1 : 0 ≤ u * (1 - ν₀) := mul_nonneg hu (by linarith [hν₀.2])
  have h2 : 0 ≤ u * ν₀ := mul_nonneg hu hν₀.1
  intro r
  fin_cases r
  · simp [moranRate]
  · simpa [moranRate] using h0
  · simpa [moranRate] using h1
  · simpa [moranRate] using h2

/-- **The Moran model of size `N`** with selection rate `s`, mutation rate `u` and probability
`ν₀` that a mutation produces type `0`, given nonnegative rate constants `h`: the stochastic
reaction network `moranNetwork` with the mass-action propensities of `moranRate s u ν₀` at system
size `N`. For `N > 0`, with `z₀` fit and `z₁` unfit individuals, an offspring of type `1` replaces
an individual of type `0` at rate `z₀ z₁ / N`, an offspring of type `0` replaces one of type `1` at
rate `(1 + s) z₀ z₁ / N`, and the type changes by mutation from `0` to `1` at rate `u ν₁ z₀` and
from `1` to `0` at rate `u ν₀ z₁` (`moranModel_propensity`). -/
noncomputable def moranModel (h : ∀ r, 0 ≤ moranRate s u ν₀ r) (N : ℕ) :
    StochasticCRN (Fin 2) (Fin 4) :=
  massAction moranNetwork (moranRate s u ν₀) h N

-- The propensities of the four events of the Moran model of size `N > 0`.
theorem moranModel_propensity (h : ∀ r, 0 ≤ moranRate s u ν₀ r) {N : ℕ} (hN : 0 < N)
    (z : Fin 2 → ℕ) :
    (moranModel h N).propensity 0 z = z 0 * z 1 / N ∧
      (moranModel h N).propensity 1 z = (1 + s) * z 0 * z 1 / N ∧
      (moranModel h N).propensity 2 z = u * (1 - ν₀) * z 0 ∧
      (moranModel h N).propensity 3 z = u * ν₀ * z 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [moranModel, massAction, massActionPropensity_eq_prod, Fin.prod_univ_two,
    moranNetwork, moranRate]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> field_simp

/-! ### The mutation–selection equation for `γ = 0` -/

-- The right-hand side is the Riccati field of the linear birth–death process with killing with
-- birth rate `s`, death rate `u ν₁` and killing rate `u ν₀`.
theorem field_eq_riccati (s u ν₀ y : ℝ) :
    field s 0 u ν₀ y = riccati s (u * (1 - ν₀)) (u * ν₀) y := by
  simp only [field, riccati]
  ring

theorem isSolution_iff (y : ℝ → ℝ) :
    IsSolution s 0 u ν₀ y ↔
      IsIntegralCurveOn y (fun _ ↦ riccati s (u * (1 - ν₀)) (u * ν₀)) (Ici 0) := by
  have : (fun _ : ℝ ↦ field s 0 u ν₀) = fun _ ↦ riccati s (u * (1 - ν₀)) (u * ν₀) := by
    funext _ y
    exact field_eq_riccati s u ν₀ y
  change IsIntegralCurveOn y (fun _ ↦ field s 0 u ν₀) (Ici 0) ↔ _
  rw [this]

-- The other zero `y⋆ = (1 + u/s + √((1 - u/s)² + 4 ν₀ u/s)) / 2` of the right-hand side for
-- `s > 0` (`field_eq_mul`).
private noncomputable def otherZero (s u ν₀ : ℝ) : ℝ :=
  (1 + u / s + √((1 - u / s) ^ 2 + 4 * ν₀ * (u / s))) / 2

section Equilibrium

variable (hs : 0 ≤ s) (hu : 0 < u) (hν₀ : ν₀ ∈ Icc (0 : ℝ) 1)
include hs hu hν₀

private lemma radicand_nonneg : 0 ≤ (1 - u / s) ^ 2 + 4 * ν₀ * (u / s) := by
  have := div_nonneg hu.le hs
  have := hν₀.1
  positivity

-- For `s > 0` the right-hand side factors as `s (y - ȳ) (y - y⋆)`.
private lemma field_eq_mul (hs' : 0 < s) (y : ℝ) :
    field s 0 u ν₀ y = s * (y - equilibrium s u ν₀) * (y - otherZero s u ν₀) := by
  have hsq := Real.sq_sqrt (radicand_nonneg hs hu hν₀)
  have e1 : s * (u / s) = u := mul_div_cancel₀ u hs'.ne'
  rw [equilibrium, ite_eq_right hs'.ne', otherZero, field]
  set r := √((1 - u / s) ^ 2 + 4 * ν₀ * (u / s))
  set a := u / s
  linear_combination (y - 1 + ν₀) * e1 + (s / 4) * hsq

theorem equilibrium_mem_Icc : equilibrium s u ν₀ ∈ Icc (0 : ℝ) 1 := by
  rcases hs.eq_or_lt with rfl | hs'
  · rw [equilibrium, ite_eq_left rfl]
    exact ⟨by linarith [hν₀.2], by linarith [hν₀.1]⟩
  rw [equilibrium, ite_eq_right hs'.ne']
  have ha : 0 ≤ u / s := div_nonneg hu.le hs
  set r := √((1 - u / s) ^ 2 + 4 * ν₀ * (u / s)) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r ^ 2 = (1 - u / s) ^ 2 + 4 * ν₀ * (u / s) := Real.sq_sqrt (radicand_nonneg hs hu hν₀)
  have h1 : r ≤ 1 + u / s := by
    rw [hr]
    calc √((1 - u / s) ^ 2 + 4 * ν₀ * (u / s)) ≤ √((1 + u / s) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [hν₀.2])
      _ = 1 + u / s := Real.sqrt_sq (by linarith)
  have h2 : u / s - 1 ≤ r := by
    refine (le_abs_self _).trans ?_
    rw [hr]
    exact Real.abs_le_sqrt (by nlinarith [hν₀.1])
  constructor <;> linarith

private lemma one_le_otherZero : 1 ≤ otherZero s u ν₀ := by
  rw [otherZero]
  have h2 : 1 - u / s ≤ √((1 - u / s) ^ 2 + 4 * ν₀ * (u / s)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [hν₀.1, div_nonneg hu.le hs]))
  linarith

-- `ȳ` is a zero of the right-hand side.
theorem field_equilibrium : field s 0 u ν₀ (equilibrium s u ν₀) = 0 := by
  rcases hs.eq_or_lt with rfl | hs'
  · rw [equilibrium, ite_eq_left rfl]
    simp only [field]
    ring
  · rw [field_eq_mul hs hu hν₀ hs']
    ring

-- The right-hand side is positive below `ȳ`.
theorem field_pos_of_lt {y : ℝ} (hy : y < equilibrium s u ν₀) : 0 < field s 0 u ν₀ y := by
  rcases hs.eq_or_lt with rfl | hs'
  · rw [equilibrium, ite_eq_left rfl] at hy
    have : field 0 0 u ν₀ y = u * (1 - ν₀ - y) := by simp only [field]; ring
    rw [this]
    exact mul_pos hu (by linarith)
  · rw [field_eq_mul hs hu hν₀ hs']
    have h1 := one_le_otherZero hs hu hν₀
    have h2 := (equilibrium_mem_Icc hs hu hν₀).2
    have h3 : y - otherZero s u ν₀ < 0 := by linarith
    have h4 : y - equilibrium s u ν₀ < 0 := by linarith
    have := mul_pos hs' (mul_pos_of_neg_of_neg h4 h3)
    linarith [mul_assoc s (y - equilibrium s u ν₀) (y - otherZero s u ν₀)]

-- The right-hand side is negative between `ȳ` and `1`.
theorem field_neg_of_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (equilibrium s u ν₀) 1) :
    field s 0 u ν₀ y < 0 := by
  rcases hs.eq_or_lt with rfl | hs'
  · rw [equilibrium, ite_eq_left rfl] at hy
    have : field 0 0 u ν₀ y = u * (1 - ν₀ - y) := by simp only [field]; ring
    rw [this]
    exact mul_neg_of_pos_of_neg hu (by linarith [hy.1])
  · rw [field_eq_mul hs hu hν₀ hs']
    have h1 := one_le_otherZero hs hu hν₀
    have h3 : y - otherZero s u ν₀ < 0 := by linarith [hy.2]
    have h4 : 0 < y - equilibrium s u ν₀ := by linarith [hy.1]
    have := mul_neg_of_pos_of_neg hs' (mul_neg_of_pos_of_neg h4 h3)
    linarith [mul_assoc s (y - equilibrium s u ν₀) (y - otherZero s u ν₀)]

-- `ȳ` is stable in `[0, 1]`.
theorem stable_equilibrium :
    IsLyapunovStable (IsSolution s 0 u ν₀) (equilibrium s u ν₀) (Icc 0 1) ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution s 0 u ν₀) (equilibrium s u ν₀)
        (Icc 0 1 ∩ Metric.ball (equilibrium s u ν₀) δ) := by
  have hF := field_equilibrium hs hu hν₀
  have he := equilibrium_mem_Icc hs hu hν₀
  have hpos' : ∀ y, y < equilibrium s u ν₀ → 0 < field s 0 u ν₀ y := fun y hy ↦
    field_pos_of_lt hs hu hν₀ hy
  have hneg' : ∀ y ∈ Ioo (equilibrium s u ν₀) 1, field s 0 u ν₀ y < 0 := fun y hy ↦
    field_neg_of_mem_Ioo hs hu hν₀ hy
  generalize equilibrium s u ν₀ = e at hF he hpos' hneg' ⊢
  have hpos : ∀ y ∈ Ioo (e - 1) e, 0 < field s 0 u ν₀ y := fun y hy ↦ hpos' y hy.2
  rcases he.2.lt_or_eq with hlt | heq
  · obtain ⟨h1, h2⟩ := isLyapunovStable_of_pos_of_neg (locallyLipschitz_field s 0 u ν₀)
      (a := e) (b := e - 1) (c := 1) (by linarith) hlt hF hpos hneg' (Icc 0 1)
    refine ⟨h1, min 1 (1 - e), lt_min one_pos (by linarith), fun p hp hp0 ↦ h2 p hp ⟨hp0.1, ?_⟩⟩
    have := hp0.2
    rw [Real.ball_eq_Ioo] at this
    exact ⟨by linarith [this.1, min_le_left 1 (1 - e)],
      by linarith [this.2, min_le_right 1 (1 - e)]⟩
  · subst heq
    obtain ⟨h1, h2⟩ := isLyapunovStable_of_pos_of_subset_Iic (locallyLipschitz_field s 0 u ν₀)
      (a := 1) (b := 1 - 1) (by linarith) hF hpos (D := Icc 0 1) (fun y hy ↦ hy.2)
    refine ⟨h1, 1, one_pos, fun p hp hp0 ↦ h2 p hp ⟨hp0.1, ?_⟩⟩
    have := hp0.2
    rw [Real.ball_eq_Ioo] at this
    exact show 1 - 1 < p 0 by linarith [this.1]

-- `ȳ` is the only equilibrium in `[0, 1]` that is Lyapunov stable for the solutions started in
-- `[0, 1]`.
theorem eq_equilibrium_of_isLyapunovStable {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
    (hF : field s 0 u ν₀ e = 0) (hst : IsLyapunovStable (IsSolution s 0 u ν₀) e (Icc 0 1)) :
    e = equilibrium s u ν₀ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (field_pos_of_lt hs hu hν₀ hlt).ne' hF
  · rcases he.2.lt_or_eq with he1 | he1
    · exact (field_neg_of_mem_Ioo hs hu hν₀ ⟨hgt, he1⟩).ne hF
    · subst he1
      exact not_isLyapunovStable_of_neg (locallyLipschitz_field s 0 u ν₀) hgt hF
        (field_equilibrium hs hu hν₀) (fun y hy ↦ field_neg_of_mem_Ioo hs hu hν₀ hy)
        (D := Icc 0 1)
        (fun y hy ↦ ⟨by linarith [hy.1, (equilibrium_mem_Icc hs hu hν₀).1], hy.2.le⟩) hst

-- A solution started in `[0, 1)`, or in `[0, 1]` when `ν₀ > 0`, tends to `ȳ`.
theorem tendsto_equilibrium {y : ℝ → ℝ} (hy : IsSolution s 0 u ν₀ y)
    (hy0 : y 0 ∈ Icc (0 : ℝ) 1) (h1 : y 0 < 1 ∨ 0 < ν₀) :
    Tendsto y atTop (𝓝 (equilibrium s u ν₀)) := by
  rcases le_or_gt (y 0) (equilibrium s u ν₀) with hle | hlt
  · exact (tendsto_of_forall_mem_Ico_pos (locallyLipschitz_field s 0 u ν₀) hy hle
      (field_equilibrium hs hu hν₀) fun z hz ↦ field_pos_of_lt hs hu hν₀ hz.2).2.2
  · refine (tendsto_of_forall_mem_Ioc_neg (locallyLipschitz_field s 0 u ν₀) hy hlt.le
      (field_equilibrium hs hu hν₀) fun z hz ↦ ?_).2.2
    rcases (hz.2.trans hy0.2).lt_or_eq with hz1 | hz1
    · exact field_neg_of_mem_Ioo hs hu hν₀ ⟨hz.1, hz1⟩
    · have hν : 0 < ν₀ := by
        rcases h1 with h1 | h1
        · exact absurd (hz1 ▸ hz.2) (not_le.2 h1)
        · exact h1
      rw [hz1]
      simp only [field]
      nlinarith [mul_pos hu hν]

/-! ### The line count -/

-- The duality, for a law from `n` lines.
theorem IsLineCountLaw.hasSum_pow {n : ℕ} {p : ℝ → ℕ → ℝ} (hp : IsLineCountLaw s u ν₀ n p)
    {y : ℝ → ℝ} (hy : IsSolution s 0 u ν₀ y) (hy0 : y 0 ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun m ↦ p t m * y 0 ^ m) (y t ^ n) :=
  IsForwardSolution.hasSum_pow hs (mul_nonneg hu.le (by linarith [hν₀.2]))
    (mul_nonneg hu.le hν₀.1) hp ((isSolution_iff y).1 hy) hy0 ht

-- `P(R_t = 0) = y(t; 0)^n`.
theorem IsLineCountLaw.eq_pow {n : ℕ} {p : ℝ → ℕ → ℝ} (hp : IsLineCountLaw s u ν₀ n p)
    {y : ℝ → ℝ} (hy : IsSolution s 0 u ν₀ y) (hy0 : y 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    p t 0 = y t ^ n := by
  have h := hp.hasSum_pow hs hu hν₀ hy (by rw [hy0]; exact ⟨le_rfl, zero_le_one⟩) ht
  have hf : (fun m ↦ p t m * y 0 ^ m) = fun m ↦ if m = 0 then p t 0 else 0 := by
    funext m
    rw [hy0]
    rcases m with _ | m <;> simp
  rw [hf] at h
  exact (hasSum_ite_eq 0 (p t 0)).unique h

-- `P(R_t ≠ Δ) = y(t; 1)^n`.
theorem IsLineCountLaw.hasSum_one {n : ℕ} {p : ℝ → ℕ → ℝ} (hp : IsLineCountLaw s u ν₀ n p)
    {y : ℝ → ℝ} (hy : IsSolution s 0 u ν₀ y) (hy0 : y 0 = 1) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (p t) (y t ^ n) := by
  have h := hp.hasSum_pow hs hu hν₀ hy (by rw [hy0]; exact ⟨zero_le_one, le_rfl⟩) ht
  simpa [hy0] using h

end Equilibrium

-- The value of `ȳ` in the cases of the source's Lemma 5.
theorem equilibrium_of_eq_one (hs : 0 ≤ s) (hu : 0 < u) (h : ν₀ = 1) :
    equilibrium s u ν₀ = 0 := by
  subst h
  rcases hs.eq_or_lt with rfl | hs'
  · rw [equilibrium, ite_eq_left rfl]
    ring
  · rw [equilibrium, ite_eq_right hs'.ne']
    have ha : 0 ≤ u / s := div_nonneg hu.le hs
    have : (1 - u / s) ^ 2 + 4 * 1 * (u / s) = (1 + u / s) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by linarith)]
    ring

theorem equilibrium_of_eq_zero_of_lt (hu : 0 < u) (h : ν₀ = 0) (hus : u < s) :
    equilibrium s u ν₀ = u / s := by
  subst h
  have hs' : 0 < s := hu.trans hus
  rw [equilibrium, ite_eq_right hs'.ne']
  have ha : u / s < 1 := (div_lt_one hs').2 hus
  have : (1 - u / s) ^ 2 + 4 * 0 * (u / s) = (1 - u / s) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by linarith)]
  ring

theorem equilibrium_of_eq_zero_of_le (hs : 0 ≤ s) (h : ν₀ = 0) (hsu : s ≤ u) :
    equilibrium s u ν₀ = 1 := by
  subst h
  rcases hs.eq_or_lt with rfl | hs'
  · rw [equilibrium, ite_eq_left rfl]
    ring
  · rw [equilibrium, ite_eq_right hs'.ne']
    have ha : 1 ≤ u / s := (one_le_div hs').2 hsu
    have : (1 - u / s) ^ 2 + 4 * 0 * (u / s) = (u / s - 1) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by linarith)]
    ring

/-! ### The Moran model -/

-- The mass-action field of the Moran model at `(1 - y, y)` is `(-F(y), F(y))`.
theorem massActionField_moran (s u ν₀ y : ℝ) :
    moranNetwork.massActionField (moranRate s u ν₀) ![1 - y, y] =
      ![-field s 0 u ν₀ y, field s 0 u ν₀ y] := by
  funext i
  fin_cases i <;>
    simp [ReactionNetwork.massActionField, moranNetwork, moranRate, Fin.sum_univ_four, field] <;>
    ring

-- A solution on `[0, ∞)`, continued linearly to negative times, has the two-sided derivative
-- `F(y t)` at every `t ≥ 0`.
private lemma hasDerivAt_extend {F : ℝ → ℝ} {y : ℝ → ℝ}
    (hy : IsIntegralCurveOn y (fun _ ↦ F) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ if τ < 0 then y 0 + τ * F (y 0) else y τ) (F (y t)) t := by
  rcases ht.eq_or_lt with rfl | ht
  · have hright : HasDerivWithinAt (fun τ ↦ if τ < 0 then y 0 + τ * F (y 0) else y τ)
        (F (y 0)) (Ici 0) 0 :=
      (hy 0 le_rfl).congr (fun τ hτ ↦ by simp [not_lt.2 (mem_Ici.1 hτ)]) (by simp)
    have hlin : HasDerivAt (fun τ ↦ y 0 + τ * F (y 0)) (F (y 0)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (F (y 0))).const_add (y 0)
    have hleft : HasDerivWithinAt (fun τ ↦ if τ < 0 then y 0 + τ * F (y 0) else y τ)
        (F (y 0)) (Iic 0) 0 := by
      refine hlin.hasDerivWithinAt.congr (fun τ hτ ↦ ?_) (by simp)
      rcases (mem_Iic.1 hτ).lt_or_eq with h | h
      · simp [h]
      · simp [h]
    have := hleft.union hright
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have heq : (fun τ ↦ if τ < 0 then y 0 + τ * F (y 0) else y τ) =ᶠ[𝓝 t] y := by
      filter_upwards [lt_mem_nhds ht] with τ hτ
      simp [not_lt.2 hτ.le]
    exact ((hy t ht.le).hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq heq

-- **The Moran limit** (Baake, Cordero and Hummel 2018, Section 2, after Kurtz 1970): for Moran
-- chains of size `N` driven by unit-rate Poisson processes whose scaled initial counts converge in
-- probability to `(1 - y(0), y(0))`, the scaled type-`1` count converges to the solution `y`,
-- uniformly on `[0, T]` in probability.
theorem tendsto_moran (hs : 0 ≤ s) (hu : 0 ≤ u) (hν₀ : ν₀ ∈ Icc (0 : ℝ) 1) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Fin 4 → ℝ≥0 → Ω → ℕ} {X : ℕ → Ω → ℝ → Fin 2 → ℕ} {y : ℝ → ℝ}
    (hY : ∀ N r, IsPoissonProcess (Y N r) 1 μ)
    (hX : ∀ N, ∀ᵐ ω ∂μ, IsChainPath (moranModel (moranRate_nonneg hs hu hν₀) N)
      (fun r a ↦ Y N r a ω) (X N ω))
    (hy : IsSolution s 0 u ν₀ y)
    (hinit : ∀ δ, 0 < δ → Tendsto (fun N ↦ μ {ω | δ ≤ |(X N ω 0 0 : ℝ) / N - (1 - y 0)| +
      |(X N ω 0 1 : ℝ) / N - y 0|}) atTop (𝓝 0))
    (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ μ {ω | ∃ t ∈ Icc 0 T, ε ≤ |(X N ω t 1 : ℝ) / N - y t|}) atTop (𝓝 0) := by
  set z : ℝ → ℝ := fun τ ↦ if τ < 0 then y 0 + τ * field s 0 u ν₀ (y 0) else y τ with hzdef
  set x : ℝ → Fin 2 → ℝ := fun τ ↦ ![1 - z τ, z τ] with hxdef
  have hz : ∀ τ, 0 ≤ τ → z τ = y τ := fun τ hτ ↦ by simp [z, not_lt.2 hτ]
  have hode : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun τ ↦ x τ i)
      (moranNetwork.massActionField (moranRate s u ν₀) (x t) i) t := by
    intro t ht i
    have hd := hasDerivAt_extend (F := field s 0 u ν₀) hy ht
    rw [show x t = ![1 - z t, z t] from rfl, massActionField_moran, hz t ht]
    fin_cases i
    · simpa [x] using hd.const_sub 1
    · simpa [x] using hd
  have hinit' : ∀ δ, 0 < δ →
      Tendsto (fun N ↦ μ {ω | δ ≤ deviation N (X N ω) x 0}) atTop (𝓝 0) := by
    intro δ hδ
    have hset : ∀ N : ℕ, {ω | δ ≤ deviation N (X N ω) x 0} =
        {ω | δ ≤ |(X N ω 0 0 : ℝ) / N - (1 - y 0)| + |(X N ω 0 1 : ℝ) / N - y 0|} := by
      intro N
      ext ω
      simp [deviation, l1Norm, scaled, Fin.sum_univ_two, x, hz 0 le_rfl]
    simp only [hset]
    exact hinit δ hδ
  have key := tendsto_measure_deviation_massAction moranNetwork (moranRate_nonneg hs hu hν₀) hY
    hX hode hinit' T hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds key (fun _ ↦ zero_le)
    fun N ↦ measure_mono ?_
  rintro ω ⟨t, htT, hle⟩
  refine ⟨t, htT, hle.trans ?_⟩
  simp only [deviation, l1Norm, scaled, Fin.sum_univ_two, x, hz t htT.1, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [abs_nonneg ((X N ω t 0 : ℝ) / N - (1 - y t))]

/-! ### The duality and the absorption of the line count -/

/-- **Killed ancestral selection graph duality for the mutation–selection equation** (Baake,
Cordero and Hummel 2018; numbered as in arXiv:1710.04573v2). Let `s ≥ 0`, `u > 0` and
`ν₀ ∈ [0, 1]`, with `ν₁ = 1 - ν₀`; write `F = field s 0 u ν₀` for the right-hand side
`-s y (1 - y) - u ν₀ y + u ν₁ (1 - y)` of the mutation–selection equation (eq. (2.1)),
`ȳ = equilibrium s u ν₀`, and `R` for the line count of the killed ancestral selection graph, whose
laws `p t m = P(R_t = m | R_0 = n)` are the solutions of `IsLineCountLaw s u ν₀ n`
(Definition 1, eq. (4.1)), with `P(R_t = Δ | R_0 = n) = 1 - ∑ m, p t m`.

1. **Moran limit** (Section 2). On a probability space `(Ω, μ)`, let `X N` be, for each `N`, a
   Moran chain of size `N` (`moranModel`) in Kurtz's time-change representation: almost every path
   solves the equations of `IsChainPath` driven by unit-rate Poisson processes `Y N r`. Let `y`
   solve the mutation–selection equation on `[0, ∞)`. If the scaled initial counts
   `(X^N_0(0) / N, X^N_1(0) / N)` converge in probability to `(1 - y(0), y(0))`, then for every
   `T` and `ε > 0`, `P(∃ t ∈ [0, T], ε ≤ |X^N_1(t) / N - y(t)|) → 0` as `N → ∞`: the scaled count
   of type `1` converges to `y` uniformly on compacts in probability. (The events are not assumed
   measurable; `μ` is applied to them as an outer measure.)
2. `F(y) = s y² - (s + u) y + u ν₁`, a Riccati equation; `ȳ ∈ [0, 1]` is an equilibrium,
   `F(ȳ) = 0`, and it is stable in `[0, 1]`: Lyapunov stable for the solutions on `[0, ∞)` started
   in `[0, 1]`, and attracting those that start within some `δ > 0` of it; it is the only
   equilibrium in `[0, 1]` that is Lyapunov stable for these solutions (eq. (2.3)).
3. For every `n` the forward equations of the line count have a solution from `n` lines, and two
   solutions from `n` lines agree at every time `t ≥ 0`.
4. **Duality** (Theorem 2). For every `n`, every law `p` from `n` lines, every solution `y` with
   `y(0) ∈ [0, 1]` and every `t ≥ 0`, `∑ m, p t m y(0)^m = y(t)^n`; with `y₀^Δ = 0` this is
   `y(t; y₀)^n = E[y₀^{R_t} | R_0 = n]`.
5. **Martingale** (Corollary 4). `E[ȳ^{R_r} | R_0 = n] = ȳ^n` for every `n` and every `r ≥ 0`,
   the identity from which the source deduces that `(ȳ^{R_r})_{r ≥ 0}` is a martingale.
6. **Absorption** (Corollary 6). `P(R_r = 0 | R_0 = n) → ȳ^n` as `r → ∞`; for `n = 1`, `ȳ` is the
   probability `P(lim_{r → ∞} R_r = 0 | R_0 = 1)` of absorption in `0`, as `0` is absorbing.
7. **The four cases** (Lemma 5), for `n ≥ 1` lines:
   (i) if `ν₀ = 1`, `ȳ = 0` and `P(R_r ≠ Δ) → 0`: `R` is absorbed in `Δ` almost surely;
   (ii) if `ν₀ ∈ (0, 1)`, `P(R_r ∉ {0, Δ}) → 0`: `R` is absorbed in `{0, Δ}` almost surely;
   (iii) if `ν₀ = 0` and `u < s`, `ȳ = u / s < 1`, `P(R_r = 0) → (u / s)^n < 1`,
   `P(R_r = Δ) = 0` for every `r ≥ 0`, and `P(1 ≤ R_r ≤ K) → 0` for every `K`: `R` is absorbed in
   `0` with probability `(u / s)^n < 1`, and the rest of its mass leaves every finite set;
   (iv) if `ν₀ = 0` and `s ≤ u`, `ȳ = 1` and `P(R_r = 0) → 1`: `R` is absorbed in `0` almost
   surely.

In (iii) the fit type persists (`ȳ < 1`), in (iv) it is lost (`ȳ = 1`); the switch at `u = s` for
unidirectional mutation is the error threshold. -/
theorem duality_and_absorption (hs : 0 ≤ s) (hu : 0 < u) (hν₀ : ν₀ ∈ Icc (0 : ℝ) 1) :
    (∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Y : ℕ → Fin 4 → ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ → Fin 2 → ℕ) (y : ℝ → ℝ),
      (∀ N r, IsPoissonProcess (Y N r) 1 μ) →
      (∀ N, ∀ᵐ ω ∂μ, IsChainPath (moranModel (moranRate_nonneg hs hu.le hν₀) N)
        (fun r a ↦ Y N r a ω) (X N ω)) →
      IsSolution s 0 u ν₀ y →
      (∀ δ, 0 < δ → Tendsto (fun N ↦ μ {ω | δ ≤ |(X N ω 0 0 : ℝ) / N - (1 - y 0)| +
        |(X N ω 0 1 : ℝ) / N - y 0|}) atTop (𝓝 0)) →
      ∀ T ε, 0 < ε →
        Tendsto (fun N ↦ μ {ω | ∃ t ∈ Icc 0 T, ε ≤ |(X N ω t 1 : ℝ) / N - y t|}) atTop
          (𝓝 0)) ∧
    (∀ y, field s 0 u ν₀ y = s * y ^ 2 - (s + u) * y + u * (1 - ν₀)) ∧
    equilibrium s u ν₀ ∈ Icc (0 : ℝ) 1 ∧ field s 0 u ν₀ (equilibrium s u ν₀) = 0 ∧
    (IsLyapunovStable (IsSolution s 0 u ν₀) (equilibrium s u ν₀) (Icc 0 1) ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution s 0 u ν₀) (equilibrium s u ν₀)
        (Icc 0 1 ∩ Metric.ball (equilibrium s u ν₀) δ)) ∧
    (∀ e ∈ Icc (0 : ℝ) 1, field s 0 u ν₀ e = 0 →
      IsLyapunovStable (IsSolution s 0 u ν₀) e (Icc 0 1) → e = equilibrium s u ν₀) ∧
    (∀ n, ∃ p, IsLineCountLaw s u ν₀ n p) ∧
    (∀ n p q, IsLineCountLaw s u ν₀ n p → IsLineCountLaw s u ν₀ n q → ∀ t, 0 ≤ t → p t = q t) ∧
    (∀ n p, IsLineCountLaw s u ν₀ n p → ∀ y, IsSolution s 0 u ν₀ y → y 0 ∈ Icc (0 : ℝ) 1 →
      ∀ t, 0 ≤ t → HasSum (fun m ↦ p t m * y 0 ^ m) (y t ^ n)) ∧
    (∀ n p, IsLineCountLaw s u ν₀ n p → ∀ r, 0 ≤ r →
      HasSum (fun m ↦ p r m * equilibrium s u ν₀ ^ m) (equilibrium s u ν₀ ^ n)) ∧
    (∀ n p, IsLineCountLaw s u ν₀ n p →
      Tendsto (fun r ↦ p r 0) atTop (𝓝 (equilibrium s u ν₀ ^ n))) ∧
    (∀ n p, IsLineCountLaw s u ν₀ n p → 1 ≤ n →
      (ν₀ = 1 → equilibrium s u ν₀ = 0 ∧ Tendsto (fun r ↦ ∑' m, p r m) atTop (𝓝 0)) ∧
      (ν₀ ∈ Ioo 0 1 → Tendsto (fun r ↦ ∑' m, p r (m + 1)) atTop (𝓝 0)) ∧
      (ν₀ = 0 → u < s → equilibrium s u ν₀ = u / s ∧ u / s < 1 ∧ (u / s) ^ n < 1 ∧
        Tendsto (fun r ↦ p r 0) atTop (𝓝 ((u / s) ^ n)) ∧ (∀ r, 0 ≤ r → ∑' m, p r m = 1) ∧
        ∀ K, Tendsto (fun r ↦ ∑ m ∈ Finset.range K, p r (m + 1)) atTop (𝓝 0)) ∧
      (ν₀ = 0 → s ≤ u → equilibrium s u ν₀ = 1 ∧ Tendsto (fun r ↦ p r 0) atTop (𝓝 1))) := by
  have hd : 0 ≤ u * (1 - ν₀) := mul_nonneg hu.le (by linarith [hν₀.2])
  have hκ : 0 ≤ u * ν₀ := mul_nonneg hu.le hν₀.1
  -- solutions from `0`, `1 / 2` and `1`
  obtain ⟨y0, hy0, hy00, -⟩ := exists_isSolution (s := s) (γ := 0) hu.le hν₀
    (y₀ := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨yh, hyh, hyh0, -⟩ := exists_isSolution (s := s) (γ := 0) hu.le hν₀
    (y₀ := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨y1, hy1, hy10, -⟩ := exists_isSolution (s := s) (γ := 0) hu.le hν₀
    (y₀ := 1) ⟨zero_le_one, le_rfl⟩
  have hlim0 : Tendsto y0 atTop (𝓝 (equilibrium s u ν₀)) :=
    tendsto_equilibrium hs hu hν₀ hy0 (by rw [hy00]; exact ⟨le_rfl, zero_le_one⟩)
      (Or.inl (by rw [hy00]; exact zero_lt_one))
  have hlimh : Tendsto yh atTop (𝓝 (equilibrium s u ν₀)) :=
    tendsto_equilibrium hs hu hν₀ hyh (by rw [hyh0]; exact ⟨by norm_num, by norm_num⟩)
      (Or.inl (by rw [hyh0]; norm_num))
  -- the probability of `0` at time `r`
  have hzero : ∀ n p, IsLineCountLaw s u ν₀ n p → ∀ r, 0 ≤ r → p r 0 = y0 r ^ n :=
    fun n p hp r hr ↦ hp.eq_pow hs hu hν₀ hy0 hy00 hr
  have habs : ∀ n p, IsLineCountLaw s u ν₀ n p →
      Tendsto (fun r ↦ p r 0) atTop (𝓝 (equilibrium s u ν₀ ^ n)) := by
    intro n p hp
    refine (hlim0.pow n).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    exact (hzero n p hp r hr).symm
  refine ⟨fun μ _ Y X y hY hX hy hinit T ε hε ↦
      tendsto_moran hs hu.le hν₀ hY hX hy hinit T hε,
    fun y ↦ by simp only [field]; ring, equilibrium_mem_Icc hs hu hν₀,
    field_equilibrium hs hu hν₀, stable_equilibrium hs hu hν₀,
    fun e he hF hst ↦ eq_equilibrium_of_isLyapunovStable hs hu hν₀ he hF hst,
    fun n ↦ exists_isForwardSolution hs hd hκ n,
    fun n p q hp hq t ht ↦ IsForwardSolution.eq hs hd hκ hp hq ht,
    fun n p hp y hy hy0 t ht ↦ hp.hasSum_pow hs hu hν₀ hy hy0 ht, ?_, habs, ?_⟩
  · -- the martingale property: the constant solution `ȳ`
    intro n p hp r hr
    have hc : IsSolution s 0 u ν₀ (fun _ ↦ equilibrium s u ν₀) := fun t _ ↦ by
      simpa [field_equilibrium hs hu hν₀] using
        hasDerivWithinAt_const t (Ici 0) (equilibrium s u ν₀)
    exact hp.hasSum_pow hs hu hν₀ hc (equilibrium_mem_Icc hs hu hν₀) hr
  intro n p hp hn
  have hsum1 : ∀ r, 0 ≤ r → HasSum (p r) (y1 r ^ n) := fun r hr ↦
    hp.hasSum_one hs hu hν₀ hy1 hy10 hr
  refine ⟨fun h1 ↦ ⟨equilibrium_of_eq_one hs hu h1, ?_⟩, fun h01 ↦ ?_, fun h0 hus ↦ ?_,
    fun h0 hsu ↦ ⟨equilibrium_of_eq_zero_of_le hs h0 hsu, ?_⟩⟩
  · -- (i) `ν₀ = 1`
    have hlim1 : Tendsto y1 atTop (𝓝 (equilibrium s u ν₀)) :=
      tendsto_equilibrium hs hu hν₀ hy1 (by rw [hy10]; exact ⟨zero_le_one, le_rfl⟩)
        (Or.inr (by rw [h1]; exact zero_lt_one))
    rw [equilibrium_of_eq_one hs hu h1] at hlim1
    have := hlim1.pow n
    rw [zero_pow (by omega)] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    exact (hsum1 r hr).tsum_eq.symm
  · -- (ii) `ν₀ ∈ (0, 1)`
    have hlim1 : Tendsto y1 atTop (𝓝 (equilibrium s u ν₀)) :=
      tendsto_equilibrium hs hu hν₀ hy1 (by rw [hy10]; exact ⟨zero_le_one, le_rfl⟩)
        (Or.inr h01.1)
    have := (hlim1.pow n).sub (hlim0.pow n)
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    have h := (hasSum_nat_add_iff' 1).2 (hsum1 r hr)
    simp only [Finset.sum_range_one] at h
    rw [h.tsum_eq, hzero n p hp r hr]
  · -- (iii) `ν₀ = 0` and `u < s`
    have hs' : 0 < s := hu.trans hus
    have he := equilibrium_of_eq_zero_of_lt hu h0 hus
    have hlt : u / s < 1 := (div_lt_one hs').2 hus
    have hpow : (u / s) ^ n < 1 := pow_lt_one₀ (div_nonneg hu.le hs) hlt (by omega)
    have hone : IsSolution s 0 u ν₀ (fun _ ↦ 1) := fun t _ ↦ by
      have hF : field s 0 u ν₀ 1 = 0 := by simp [field, h0]
      simpa [hF] using hasDerivWithinAt_const t (Ici 0) (1 : ℝ)
    refine ⟨he, hlt, hpow, he ▸ habs n p hp, fun r hr ↦ ?_, fun K ↦ ?_⟩
    · have := (hp.hasSum_one hs hu hν₀ hone rfl hr).tsum_eq
      rw [this, one_pow]
    · -- compare with the generating function at `1 / 2`
      have hgen : ∀ r, 0 ≤ r → HasSum (fun m ↦ p r m * (1 / 2 : ℝ) ^ m) (yh r ^ n) := by
        intro r hr
        have := hp.hasSum_pow hs hu hν₀ hyh (by rw [hyh0]; exact ⟨by norm_num, by norm_num⟩) hr
        rwa [hyh0] at this
      have hbound : ∀ r, 0 ≤ r → ∑ m ∈ Finset.range K, p r (m + 1) ≤
          (yh r ^ n - y0 r ^ n) / (1 / 2 : ℝ) ^ K := by
        intro r hr
        have hle := sum_le_hasSum (Finset.range (K + 1)) (fun m _ ↦ mul_nonneg
          (hp.nonneg r hr m) (pow_nonneg (by norm_num) m)) (hgen r hr)
        rw [Finset.sum_range_succ', pow_zero, mul_one, hzero n p hp r hr] at hle
        rw [le_div_iff₀ (by positivity), Finset.sum_mul]
        have hmono : ∀ m ∈ Finset.range K, p r (m + 1) * (1 / 2 : ℝ) ^ K ≤
            p r (m + 1) * (1 / 2 : ℝ) ^ (m + 1) := by
          intro m hm
          refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg r hr _)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (Nat.succ_le_of_lt (Finset.mem_range.1 hm))
        linarith [Finset.sum_le_sum hmono]
      have hlimb : Tendsto (fun r ↦ (yh r ^ n - y0 r ^ n) / (1 / 2 : ℝ) ^ K) atTop (𝓝 0) := by
        have := ((hlimh.pow n).sub (hlim0.pow n)).div_const ((1 / 2 : ℝ) ^ K)
        rwa [sub_self, zero_div] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimb ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with r hr
        exact Finset.sum_nonneg fun m _ ↦ hp.nonneg r hr _
      · filter_upwards [eventually_ge_atTop 0] with r hr
        exact hbound r hr
  · -- (iv) `ν₀ = 0` and `s ≤ u`
    have := habs n p hp
    rwa [equilibrium_of_eq_zero_of_le hs h0 hsu, one_pow] at this

end Domains.Biology.PopulationGenetics.KilledAncestralSelectionGraph
