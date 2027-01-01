/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Ring.Lemmas
import Domains.Biology.StatisticalGenetics.LanderGreenTransitionKroneckerStochastic
import MathlibExt.Probability.MarkovChain.AbelResolvent

/-!
# Stationary probabilities of basins and cycles of a Boolean map

A nonzero random mask replaces a deterministic step. Discounting each landing state by
the time left to the cycle gives an exact balance identity. A uniform lower bound after
conditioning on a basin avoids any assumption on the limiting mass of that basin.
-/

@[expose] public noncomputable section

open Finset Filter Function Topology

namespace FlipBasins

/-- The Boolean cube with `n` coordinates.

Source: Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network
models", Current Genomics 10 (2009), 511–525, Section 3.2.1 (Eqs. (9)–(19), Theorems 1–2,
Lemmas 1–3) and Section 3.2.2, <https://doi.org/10.2174/138920209789208237> (PMC2808677).
(not read; unverified)

Source: M. Brun, E. R. Dougherty, I. Shmulevich, "Steady-state probabilities for attractors
in probabilistic Boolean networks", Signal Processing 85 (2005), 1993–2013.
(not read; unverified) -/
abbrev State (n : ℕ) := Fin n → Bool

/-- A Boolean update map with its partition into basins of attraction. Each basin has a
nonempty cycle and the depth is the number of deterministic steps left to its cycle.

Source: Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network
models", Current Genomics 10 (2009), 511–525, Section 3.2.1 (Eqs. (9)–(19), Theorems 1–2,
Lemmas 1–3) and Section 3.2.2, <https://doi.org/10.2174/138920209789208237> (PMC2808677).
(not read; unverified)

Source: M. Brun, E. R. Dougherty, I. Shmulevich, "Steady-state probabilities for attractors
in probabilistic Boolean networks", Signal Processing 85 (2005), 1993–2013.
(not read; unverified) -/
structure Dynamics (n m : ℕ) where
  /-- At least one bit can flip. -/
  dim : 0 < n
  /-- Synchronous deterministic update. -/
  f : State n → State n
  /-- Index of the basin containing a state. -/
  basin : State n → Fin m
  /-- Deterministic steps preserve the basin. -/
  stays : ∀ x, basin (f x) = basin x
  /-- States on the attractor of each basin. -/
  cycle : Fin m → Finset (State n)
  /-- Each cycle has a state. -/
  pos : ∀ i, (cycle i).Nonempty
  /-- The cycle lies in the named basin. -/
  inside : ∀ i x, x ∈ cycle i → basin x = i
  /-- A deterministic update stays on the cycle. -/
  shift : ∀ i x, x ∈ cycle i → f x ∈ cycle i
  /-- Every cycle state is visited within one period. -/
  orbit : ∀ i x, x ∈ cycle i → ∀ y ∈ cycle i, ∃ j < (cycle i).card, f^[j] x = y
  /-- Distance to the cycle in deterministic steps. -/
  depth : State n → ℕ
  /-- Depth vanishes precisely on a cycle. -/
  enter : ∀ x, depth x = 0 ↔ x ∈ cycle (basin x)
  /-- Each transient step uses one unit of depth. -/
  decrease : ∀ x, depth x ≠ 0 → depth (f x) + 1 = depth x

namespace Dynamics

variable {n m : ℕ} (D : Dynamics n m)

/-- The value $(1-p)^n$ for real `p`. For $0\le p\le 1$ it is the probability that none of
`n` independent bits flips at rate `p`, so the deterministic map is used.

Source: Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network
models", Current Genomics 10 (2009), 511–525, Section 3.2.1 (Eqs. (9)–(19), Theorems 1–2,
Lemmas 1–3) and Section 3.2.2, <https://doi.org/10.2174/138920209789208237> (PMC2808677).
(not read; unverified)

Source: M. Brun, E. R. Dougherty, I. Shmulevich, "Steady-state probabilities for attractors
in probabilistic Boolean networks", Signal Processing 85 (2005), 1993–2013.
(not read; unverified) -/
def b (n : ℕ) (p : ℝ) := (1 - p) ^ n

/-- For $n>0$ and $0<p<1$, the probability of landing at `x` from `y` conditional on a
nonzero mask. The diagonal is zero. Division at a vanishing denominator returns zero.
For $n=0$ no nonzero mask exists and the only row sums to zero.

Source: Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network
models", Current Genomics 10 (2009), 511–525, Section 3.2.1 (Eqs. (9)–(19), Theorems 1–2,
Lemmas 1–3) and Section 3.2.2, <https://doi.org/10.2174/138920209789208237> (PMC2808677).
(not read; unverified)

Source: M. Brun, E. R. Dougherty, I. Shmulevich, "Steady-state probabilities for attractors
in probabilistic Boolean networks", Signal Processing 85 (2005), 1993–2013.
(not read; unverified) -/
def kernel (p : ℝ) (y x : State n) :=
  if y = x then 0 else p ^ hammingDist y x * (1 - p) ^ (n - hammingDist y x) / (1 - b n p)

/-- Nonnegativity, unit mass and the stationarity equations. For $0<p<1$ these describe
a stationary law of the mixture in which a nonempty mask replaces the deterministic step.

Source: Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network
models", Current Genomics 10 (2009), 511–525, Section 3.2.1 (Eqs. (9)–(19), Theorems 1–2,
Lemmas 1–3) and Section 3.2.2, <https://doi.org/10.2174/138920209789208237> (PMC2808677).
(not read; unverified)

Source: M. Brun, E. R. Dougherty, I. Shmulevich, "Steady-state probabilities for attractors
in probabilistic Boolean networks", Signal Processing 85 (2005), 1993–2013.
(not read; unverified) -/
def stationary (p : ℝ) (π : State n → ℝ) : Prop :=
  (∀ y, 0 ≤ π y) ∧ (∑ y, π y = 1) ∧ ∀ x, π x =
    ∑ y, π y * ((if D.f y = x then b n p else 0) + (1 - b n p) * kernel p y x)

/-- The states in basin `i`.

Source: Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network
models", Current Genomics 10 (2009), 511–525, Section 3.2.1 (Eqs. (9)–(19), Theorems 1–2,
Lemmas 1–3) and Section 3.2.2, <https://doi.org/10.2174/138920209789208237> (PMC2808677).
(not read; unverified)

Source: M. Brun, E. R. Dougherty, I. Shmulevich, "Steady-state probabilities for attractors
in probabilistic Boolean networks", Signal Processing 85 (2005), 1993–2013.
(not read; unverified) -/
def basinSet (i : Fin m) := univ.filter fun x => D.basin x = i

/-- The total mass of basin `i` under `π`.

Source: Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network
models", Current Genomics 10 (2009), 511–525, Section 3.2.1 (Eqs. (9)–(19), Theorems 1–2,
Lemmas 1–3) and Section 3.2.2, <https://doi.org/10.2174/138920209789208237> (PMC2808677).
(not read; unverified)

Source: M. Brun, E. R. Dougherty, I. Shmulevich, "Steady-state probabilities for attractors
in probabilistic Boolean networks", Signal Processing 85 (2005), 1993–2013.
(not read; unverified) -/
def mass (π : State n → ℝ) (i : Fin m) := ∑ y ∈ D.basinSet i, π y

/-- Restrict `π` to basin `i`, divide by its mass and extend by zero outside the basin.
At zero mass the quotient is zero. For a probability vector with positive basin mass this
is the conditional law within the basin. If `π` is stationary and a perturbation occurs
with positive probability independently of the state, this is also the law just before
a perturbation conditional on being in basin `i`.

Source: Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network
models", Current Genomics 10 (2009), 511–525, Section 3.2.1 (Eqs. (9)–(19), Theorems 1–2,
Lemmas 1–3) and Section 3.2.2, <https://doi.org/10.2174/138920209789208237> (PMC2808677).
(not read; unverified)

Source: M. Brun, E. R. Dougherty, I. Shmulevich, "Steady-state probabilities for attractors
in probabilistic Boolean networks", Signal Processing 85 (2005), 1993–2013.
(not read; unverified) -/
def cond (π : State n → ℝ) (i : Fin m) (y : State n) :=
  if D.basin y = i then π y / D.mass π i else 0

/-- The uniform probability vector on the cycle of basin `i`, zero off the cycle.

Source: Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network
models", Current Genomics 10 (2009), 511–525, Section 3.2.1 (Eqs. (9)–(19), Theorems 1–2,
Lemmas 1–3) and Section 3.2.2, <https://doi.org/10.2174/138920209789208237> (PMC2808677).
(not read; unverified)

Source: M. Brun, E. R. Dougherty, I. Shmulevich, "Steady-state probabilities for attractors
in probabilistic Boolean networks", Signal Processing 85 (2005), 1993–2013.
(not read; unverified) -/
def uniform (i : Fin m) (y : State n) : ℝ :=
  if y ∈ D.cycle i then 1 / (D.cycle i).card else 0

/-- For $0<p<1$ and a family `ν` of within-basin probability laws, the jump probability
from basin `i` to `k` conditional on a nonzero mask. When `discount` is true each landing
state is also weighted by the probability of no further perturbation during the deterministic
steps to the destination cycle.

Source: Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network
models", Current Genomics 10 (2009), 511–525, Section 3.2.1 (Eqs. (9)–(19), Theorems 1–2,
Lemmas 1–3) and Section 3.2.2, <https://doi.org/10.2174/138920209789208237> (PMC2808677).
(not read; unverified)

Source: M. Brun, E. R. Dougherty, I. Shmulevich, "Steady-state probabilities for attractors
in probabilistic Boolean networks", Signal Processing 85 (2005), 1993–2013.
(not read; unverified) -/
def jump (p : ℝ) (ν : Fin m → State n → ℝ) (i k : Fin m) (discount : Bool) :=
  ∑ x ∈ D.basinSet k, ∑ y ∈ D.basinSet i,
    kernel p y x * ν i y * (if discount then b n p ^ D.depth x else 1)

/-- The basin masses form a probability vector stationary for the stochastic jump matrix.
Each is positive. The same inflow with the depth discount gives the exact cycle masses.

Source: Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network
models", Current Genomics 10 (2009), 511–525, Section 3.2.1 (Eqs. (9)–(19), Theorems 1–2,
Lemmas 1–3) and Section 3.2.2, <https://doi.org/10.2174/138920209789208237> (PMC2808677).
(not read; unverified)

Source: M. Brun, E. R. Dougherty, I. Shmulevich, "Steady-state probabilities for attractors
in probabilistic Boolean networks", Signal Processing 85 (2005), 1993–2013.
(not read; unverified) -/
def balance (p : ℝ) (π : State n → ℝ) : Prop :=
  (∑ i, D.mass π i) = 1 ∧
  (∀ i, (∀ k, 0 ≤ D.jump p (D.cond π) i k false) ∧
    (∑ k, D.jump p (D.cond π) i k false) = 1) ∧
  ∀ k, 0 < D.mass π k ∧ D.mass π k = ∑ i, D.mass π i * D.jump p (D.cond π) i k false ∧
    (∑ x ∈ D.cycle k, π x) = ∑ i, D.mass π i * D.jump p (D.cond π) i k true

variable {D} {π : State n → ℝ} {p : ℝ}

private lemma error_of_lower {S : Type*} [Fintype S] {u v : S → ℝ} {c : ℝ}
    (hu : ∀ y, 0 ≤ u y) (hu₁ : ∑ y, u y = 1) (hv₁ : ∑ y, v y = 1)
    (hc : c ≤ 1) (h : ∀ y, c * u y ≤ v y) (y : S) : |v y - u y| ≤ 1 - c := by
  have hy := (single_le_sum (s := univ) (f := u) (fun z _ => hu z) (mem_univ y)).trans_eq hu₁
  have he := single_le_sum (s := univ) (f := fun z => v z - c * u z)
    (fun z _ => sub_nonneg.mpr (h z)) (mem_univ y)
  rw [sum_sub_distrib, ← mul_sum, hv₁, hu₁] at he
  rw [abs_le]
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hy), h y]
  · linarith [mul_nonneg (sub_nonneg.mpr hc) (hu y)]

private lemma no_flip (D : Dynamics n m) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < b n p ∧ b n p < 1 := by
  have h := sub_pos.mpr hp.2
  exact ⟨pow_pos h _, pow_lt_one₀ h.le (sub_lt_self _ hp.1) D.dim.ne'⟩

private lemma cycle_lower (D : Dynamics n m) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hπ : ∀ y, 0 ≤ π y) (hstep : ∀ y, a * π y ≤ π (D.f y)) (i : Fin m)
    (hM : 0 < D.mass π i) (N : ℕ) (hA : a ^ N * D.mass π i ≤ ∑ x ∈ D.cycle i, π x)
    (y : State n) : a ^ ((D.cycle i).card + N) * D.uniform i y ≤ D.cond π i y := by
  have hit (z : State n) (j : ℕ) : a ^ j * π z ≤ π (D.f^[j] z) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply', pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih ha.1).trans (hstep _)
  by_cases hy : y ∈ D.cycle i
  · have hle : ∀ z ∈ D.cycle i, a ^ (D.cycle i).card * π z ≤ π y := by
      intro z hz
      obtain ⟨j, hj, he⟩ := D.orbit i z hz y hy
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.1 ha.2 hj.le) (hπ z)).trans
        ((hit z j).trans_eq (congrArg π he))
    have hsum := sum_le_sum hle
    rw [← mul_sum, sum_const, nsmul_eq_mul] at hsum
    have hcard : (0 : ℝ) < (D.cycle i).card := by exact_mod_cast (D.pos i).card_pos
    have hbound := (mul_le_mul_of_nonneg_left hA (pow_nonneg ha.1 _)).trans hsum
    simp only [uniform, cond, hy, D.inside i y hy, ↓reduceIte]
    rw [pow_add, ← mul_div_assoc, div_le_div_iff₀ hcard hM]
    linarith
  · simp only [uniform, hy, ↓reduceIte, mul_zero, cond]
    split
    · exact div_nonneg (hπ _) hM.le
    · exact le_rfl

open WantedExt.Biology.StatisticalGenetics.LanderGreenWanted (transition_kronecker_stochastic)

private lemma bit_product (y x : State n) (p : ℝ) :
    (∏ i, if y i ≠ x i then p else 1 - p) =
      p ^ hammingDist y x * (1 - p) ^ (n - hammingDist y x) := by
  simp only [ne_eq, ite_not]
  exact ((transition_kronecker_stochastic n p).1 y x).symm

private lemma bit_weights (y : State n) (p : ℝ) :
    ∑ x : State n, p ^ hammingDist y x * (1 - p) ^ (n - hammingDist y x) = 1 :=
  (transition_kronecker_stochastic n p).2.1 y

private lemma flip_weight (D : Dynamics n m) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (y x : State n) :
    (1 - b n p) * kernel p y x =
      p ^ hammingDist y x * (1 - p) ^ (n - hammingDist y x) - (if y = x then b n p else 0) := by
  by_cases h : y = x
  · subst x
    simp [kernel, b]
  · simp only [kernel, h, ↓reduceIte, sub_zero]
    exact mul_div_cancel₀ _ (sub_pos.mpr (D.no_flip hp).2).ne'

private lemma kernel_sum (D : Dynamics n m) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (y : State n) :
    ∑ x, kernel p y x = 1 := by
  apply mul_left_cancel₀ (sub_pos.mpr (D.no_flip hp).2).ne'
  rw [mul_sum]
  simp_rw [D.flip_weight hp, sum_sub_distrib, bit_weights]
  simp

private lemma kernel_pos (D : Dynamics n m) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {y x : State n} (hne : y ≠ x) : 0 < kernel p y x := by
  simp only [kernel, hne, ↓reduceIte]
  exact div_pos (mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.mpr hp.2) _))
    (sub_pos.mpr (D.no_flip hp).2)

private lemma kernel_nn (D : Dynamics n m) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (y x : State n) :
    0 ≤ kernel p y x := by
  by_cases h : y = x
  · simp [kernel, h]
  · exact (D.kernel_pos hp h).le

private lemma kernel_le (D : Dynamics n m) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (y x : State n) :
    kernel p y x ≤ 1 :=
  (single_le_sum (f := kernel p y) (fun _ _ => D.kernel_nn hp y _) (mem_univ x)).trans_eq
    (D.kernel_sum hp y)

open Matrix MathlibExt.Probability.AbelResolvent

private def step (D : Dynamics n m) (p : ℝ) : Matrix (State n) (State n) ℝ :=
  Matrix.of fun y x => (if D.f y = x then b n p else 0) + (1 - b n p) * kernel p y x

private lemma step_law (D : Dynamics n m) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    D.step p ∈ rowStochastic ℝ (State n) ∧ ∀ y x, y ≠ x → 0 < D.step p y x := by
  obtain ⟨hb, hb'⟩ := D.no_flip hp
  have hbase (y x) : 0 ≤ if D.f y = x then b n p else 0 := by split <;> positivity
  refine ⟨mem_rowStochastic_iff_sum.mpr ⟨fun y x => ?_, fun y => ?_⟩, fun y x h => ?_⟩
  · exact add_nonneg (hbase y x) (mul_nonneg (sub_nonneg.mpr hb'.le) (D.kernel_nn hp y x))
  · simp only [step, of_apply, sum_add_distrib, ← mul_sum, D.kernel_sum hp]
    simp
  · exact add_pos_of_nonneg_of_pos (hbase y x)
      (mul_pos (sub_pos.mpr hb') (D.kernel_pos hp h))

-- Reachability also handles a one-bit negation, whose matrix need not be primitive.
private lemma unique_law (D : Dynamics n m) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! π, D.stationary p π := by
  obtain ⟨hst, hoff⟩ := D.step_law hp
  let r : State n := fun _ => false
  have hr (x : State n) : ∃ j : ℕ, 0 < (D.step p ^ j) x r := by
    by_cases h : x = r
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by rw [pow_one]; exact hoff x r h⟩
  have e (π : State n → ℝ) : D.stationary p π ↔
      (∀ x, 0 ≤ π x) ∧ (∑ x, π x = 1) ∧ π ᵥ* D.step p = π := by
    simp only [stationary, funext_iff, vecMul, dotProduct, step, of_apply]
    exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun _ => eq_comm
  simp_rw [e]
  exact existsUnique_stationary_of_reachable hst hr

private lemma state_pos (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : D.stationary p π)
    (x : State n) : 0 < π x := by
  obtain ⟨hT, hoff⟩ := D.step_law hp
  have hex : ∃ y, 0 < π y := by
    by_contra! h
    have hn := sum_nonpos (s := univ) (f := π) fun y _ => h y
    linarith [hs.2.1]
  obtain ⟨y, hy⟩ := hex
  by_cases h : y = x
  · exact h ▸ hy
  · rw [hs.2.2 x]
    exact (mul_pos hy (hoff y x h)).trans_le (single_le_sum (f := fun y => π y * D.step p y x)
      (fun y _ => mul_nonneg (hs.1 y) (hT.1 y x)) (mem_univ y))

private lemma deterministic_step (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : D.stationary p π)
    (y : State n) : b n p * π y ≤ π (D.f y) := by
  have hT := (D.step_law hp).1
  rw [hs.2.2 (D.f y), mul_comm]
  refine le_trans ?_ (single_le_sum (f := fun z => π z * D.step p z (D.f y))
    (fun z _ => mul_nonneg (hs.1 z) (hT.1 z _)) (mem_univ y))
  apply mul_le_mul_of_nonneg_left _ (hs.1 y)
  simp only [step, of_apply, ↓reduceIte]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (D.no_flip hp).2.le)
    (D.kernel_nn hp _ _))

private lemma mass_pos (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : D.stationary p π)
    (i : Fin m) : 0 < D.mass π i := by
  obtain ⟨y, hy⟩ := D.pos i
  have h : y ∈ D.basinSet i := mem_filter.mpr ⟨mem_univ _, D.inside i y hy⟩
  exact (state_pos hp hs y).trans_le (single_le_sum (f := π) (fun x _ => hs.1 x) h)

private lemma mass_le (hs : D.stationary p π) (i : Fin m) : D.mass π i ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ (D.basinSet i))
    (fun y _ _ => hs.1 y)).trans_eq hs.2.1

private lemma cond_nn (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : D.stationary p π)
    (i : Fin m) (y : State n) : 0 ≤ D.cond π i y := by
  unfold cond
  split
  · exact div_nonneg (hs.1 _) (mass_pos hp hs i).le
  · exact le_rfl

private lemma cond_sum (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : D.stationary p π) (i : Fin m) :
    ∑ y ∈ D.basinSet i, D.cond π i y = 1 := by
  calc
    _ = ∑ y ∈ D.basinSet i, π y / D.mass π i := by
      refine sum_congr rfl fun y hy => ?_
      simp [cond, (mem_filter.mp hy).2]
    _ = 1 := by rw [← sum_div]; exact div_self (mass_pos hp hs i).ne'

private lemma jump_law (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : D.stationary p π) (i : Fin m) :
    (∀ k, 0 ≤ D.jump p (D.cond π) i k false) ∧ (∑ k, D.jump p (D.cond π) i k false) = 1 := by
  simp only [jump, Bool.false_eq_true, ↓reduceIte, mul_one]
  constructor
  · exact fun k => sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (D.kernel_nn hp _ _) (cond_nn hp hs _ _)
  · unfold basinSet
    rw [sum_fiberwise, sum_comm]
    simp_rw [← sum_mul, D.kernel_sum hp, one_mul]
    exact cond_sum hp hs i

-- The distribution immediately after a perturbation, before any deterministic steps.
private def inflow (p : ℝ) (π : State n → ℝ) (x : State n) := ∑ y, π y * kernel p y x

private lemma stationary_test (hs : D.stationary p π) (g : State n → ℝ) :
    (∑ y, π y * (g y - b n p * g (D.f y))) = (1 - b n p) * ∑ x, inflow p π x * g x := by
  have he (x) : π x = (∑ y, if D.f y = x then π y * b n p else 0) +
      (1 - b n p) * inflow p π x := by
    rw [hs.2.2 x, inflow, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split <;> ring
  have he' : ∑ x, π x * g x = (∑ y, π y * (b n p * g (D.f y))) +
      (1 - b n p) * ∑ x, inflow p π x * g x := by
    calc
      _ = ∑ x, ((∑ y, if D.f y = x then π y * b n p else 0) +
          (1 - b n p) * inflow p π x) * g x := sum_congr rfl fun x _ => congrArg (· * g x) (he x)
      _ = _ := by
        simp_rw [add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul, mul_assoc]
        rw [sum_comm, mul_sum]
        simp
  simp_rw [mul_sub, sum_sub_distrib]
  linarith only [he']

private def test (D : Dynamics n m) (p : ℝ) (k : Fin m) (d : Bool) (x : State n) :=
  if D.basin x = k then (if d then b n p ^ D.depth x else 1) else 0

private lemma discount_identity (D : Dynamics n m) (p : ℝ) (k : Fin m) (d : Bool) (x : State n) :
    D.test p k d x - b n p * D.test p k d (D.f x) =
      if x ∈ (if d then D.cycle k else D.basinSet k) then 1 - b n p else 0 := by
  cases d
  · simp only [test, D.stays, Bool.false_eq_true, ↓reduceIte, basinSet, mem_filter, mem_univ,
      true_and]
    split <;> ring
  · by_cases hx : D.basin x = k
    · have hm : D.depth x = 0 ↔ x ∈ D.cycle k := by rw [D.enter, hx]
      by_cases he : x ∈ D.cycle k
      · have he' : D.depth (D.f x) = 0 := by
          rw [D.enter, D.stays, hx]
          exact D.shift k x he
        simp [test, D.stays, hx, he, he', hm.mpr he]
      · have hd := D.decrease x (mt hm.mp he)
        simp only [test, D.stays, hx, he, ↓reduceIte, ← hd, pow_succ', sub_self]
    · have he : x ∉ D.cycle k := fun h => hx (D.inside k x h)
      simp [test, D.stays, hx, he]

private lemma mass_formula (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : D.stationary p π)
    (k : Fin m) (d : Bool) :
    (∑ x ∈ (if d then D.cycle k else D.basinSet k), π x) =
      ∑ x ∈ D.basinSet k, inflow p π x * (if d then b n p ^ D.depth x else 1) := by
  have h := stationary_test hs (D.test p k d)
  simp_rw [D.discount_identity, mul_ite, mul_zero, sum_ite_mem, univ_inter, ← sum_mul] at h
  apply mul_left_cancel₀ (sub_pos.mpr (D.no_flip hp).2).ne'
  rw [mul_comm, h]
  congr 1
  simp only [basinSet, sum_filter, test, mul_ite, mul_zero]

private lemma partition_inflow (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : D.stationary p π)
    (k : Fin m) (d : Bool) :
    (∑ i, D.mass π i * D.jump p (D.cond π) i k d) =
      ∑ x ∈ D.basinSet k, inflow p π x * (if d then b n p ^ D.depth x else 1) := by
  simp only [jump, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [inflow, sum_mul, ← sum_fiberwise univ D.basin]
  refine sum_congr rfl fun i _ => sum_congr rfl fun y hy => ?_
  have hm := (mass_pos hp hs i).ne'
  have he : D.basin y = i := (mem_filter.mp hy).2
  simp only [cond, he, ↓reduceIte]
  field_simp

private lemma exact_balance (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : D.stationary p π) :
    D.balance p π := by
  refine ⟨?_, jump_law hp hs, fun k => ⟨mass_pos hp hs k, ?_, ?_⟩⟩
  · unfold mass basinSet
    rw [sum_fiberwise, hs.2.1]
  · exact (mass_formula hp hs k false).trans (partition_inflow hp hs k false).symm
  · exact (mass_formula hp hs k true).trans (partition_inflow hp hs k true).symm

private lemma cycle_mass_lower (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : D.stationary p π)
    (k : Fin m) : b n p ^ (univ.sup D.depth) * D.mass π k ≤ ∑ x ∈ D.cycle k, π x := by
  have h₀ : D.mass π k = ∑ x ∈ D.basinSet k, inflow p π x := by
    simpa only [mass, Bool.false_eq_true, ↓reduceIte, mul_one] using mass_formula hp hs k false
  have h₁ : (∑ x ∈ D.cycle k, π x) =
      ∑ x ∈ D.basinSet k, inflow p π x * b n p ^ D.depth x := mass_formula hp hs k true
  rw [h₀, h₁, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_comm]
  have hpos : 0 ≤ inflow p π x := sum_nonneg fun y _ =>
    mul_nonneg (hs.1 y) (D.kernel_nn hp y x)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (D.no_flip hp).1.le
    (D.no_flip hp).2.le (le_sup (f := D.depth) (mem_univ x))) hpos

private lemma conditional_error (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : D.stationary p π)
    (i : Fin m) (y : State n) :
    |D.cond π i y - D.uniform i y| ≤ 1 - b n p ^ ((D.cycle i).card + univ.sup D.depth) := by
  obtain ⟨hb, hb'⟩ := D.no_flip hp
  refine error_of_lower (u := D.uniform i) (v := D.cond π i) ?_ ?_ ?_
    (pow_le_one₀ hb.le hb'.le) (D.cycle_lower ⟨hb.le, hb'.le⟩ hs.1 (deterministic_step hp hs) i
      (mass_pos hp hs i) _ (cycle_mass_lower hp hs i)) y
  · intro x
    unfold uniform
    split <;> positivity
  · have hn : (D.cycle i).card ≠ 0 := (D.pos i).card_pos.ne'
    simp only [uniform, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hn)
  · have h := cond_sum hp hs i
    rw [basinSet, sum_filter] at h
    exact (sum_congr rfl (fun x _ => show D.cond π i x =
      (if D.basin x = i then D.cond π i x else 0) by unfold cond; split <;> rfl)).trans h

variable {μ : ℝ → State n → ℝ}

private lemma conditional_limit (hμ : ∀ p ∈ Set.Ioo (0 : ℝ) 1, D.stationary p (μ p))
    (i : Fin m) (y : State n) :
    Tendsto (fun p => D.cond (μ p) i y) (𝓝[>] 0) (𝓝 (D.uniform i y)) := by
  have hb : Tendsto (b n) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    unfold b
    simpa only [id_eq, sub_zero, one_pow] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (α := ℝ) (x := 𝓝 0))).pow n
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    (hb.pow ((D.cycle i).card + univ.sup D.depth))
  rw [one_pow, sub_self] at h
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with p hp
  exact conditional_error hp (hμ p hp) i y

private lemma jump_error (hμ : ∀ p ∈ Set.Ioo (0 : ℝ) 1, D.stationary p (μ p))
    (i k : Fin m) (d : Bool) : Tendsto (fun p => D.jump p (D.cond (μ p)) i k d -
      D.jump p D.uniform i k d) (𝓝[>] 0) (𝓝 0) := by
  simp only [jump, ← sum_sub_distrib, ← sub_mul, ← mul_sub]
  have hterm (x y : State n) : Tendsto (fun p =>
      kernel p y x * (D.cond (μ p) i y - D.uniform i y) *
        (if d then b n p ^ D.depth x else 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := conditional_limit hμ i y
    rw [← tendsto_sub_nhds_zero_iff] at h
    apply Tendsto.zero_mul_isBoundedUnder_le
    · refine isBoundedUnder_le_mul_tendsto_zero ?_ h
      refine ⟨1, eventually_map.mpr ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with p hp
      change ‖kernel p y x‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (D.kernel_nn hp y x)]
      exact D.kernel_le hp y x
    · refine ⟨1, eventually_map.mpr ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with p hp
      change ‖(if d then b n p ^ D.depth x else 1 : ℝ)‖ ≤ 1
      obtain ⟨hb, hb'⟩ := D.no_flip hp
      split
      · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hb.le _)]
        exact pow_le_one₀ hb.le hb'.le
      · simp
  simpa only [sum_const_zero] using tendsto_finsetSum (D.basinSet k) (fun x _ =>
    tendsto_finsetSum (D.basinSet i) (fun y _ => hterm x y))

private lemma attractor_error (hμ : ∀ p ∈ Set.Ioo (0 : ℝ) 1, D.stationary p (μ p))
    (k : Fin m) : Tendsto (fun p => (∑ x ∈ D.cycle k, μ p x) -
      ∑ i, D.mass (μ p) i * D.jump p D.uniform i k true) (𝓝[>] 0) (𝓝 0) := by
  have h (i : Fin m) : Tendsto (fun p => D.mass (μ p) i *
      (D.jump p (D.cond (μ p)) i k true - D.jump p D.uniform i k true)) (𝓝[>] 0) (𝓝 0) := by
    refine isBoundedUnder_le_mul_tendsto_zero ?_ (jump_error hμ i k true)
    refine ⟨1, eventually_map.mpr ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with p hp
    change ‖D.mass (μ p) i‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (mass_pos hp (hμ p hp) i)]
    exact mass_le (hμ p hp) i
  have ht := tendsto_finsetSum univ (fun i _ => h i)
  rw [sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with p hp
  have he := (exact_balance hp (hμ p hp)).2.2 k
  simp only [mul_sub, sum_sub_distrib, he.2.2]

variable (D)

/-- With independent Bernoulli masks of parameter $0<p<1$, the all-zero mask applies the
Boolean map. All other masks flip their indicated bits. The full transition is the mixture
of the deterministic update and the conditional flip kernel. Both the full transition and
the conditional flip kernel have nonnegative entries and every row sums to one.
For a stationary law, restricting to a basin and conditioning also on a nonzero mask gives
`cond`, since the coin has the same probability at every state.

Source: Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network
models", Current Genomics 10 (2009), 511–525, Section 3.2.1 (Eqs. (9)–(19), Theorems 1–2,
Lemmas 1–3) and Section 3.2.2, <https://doi.org/10.2174/138920209789208237> (PMC2808677).
(not read; unverified)

Source: M. Brun, E. R. Dougherty, I. Shmulevich, "Steady-state probabilities for attractors
in probabilistic Boolean networks", Signal Processing 85 (2005), 1993–2013.
(not read; unverified) -/
theorem one_update (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let T := fun y x => (if D.f y = x then b n p else 0) + (1 - b n p) * kernel p y x
    (∀ y x, (∑ γ : State n,
      if (if γ = (fun _ => false) then D.f y else fun i => y i ^^ γ i) = x then
        ∏ i, if γ i then p else 1 - p
      else 0) = T y x) ∧
    (∀ y, (∀ x, 0 ≤ T y x) ∧ (∑ x, T y x) = 1) ∧
    (∀ y : State n, (∀ x, 0 ≤ kernel p y x) ∧ (∑ x, kernel p y x) = 1) ∧
    ∀ π, D.stationary p π → ∀ i y, D.cond π i y =
      (if D.basin y = i then π y * (1 - b n p) else 0) / (D.mass π i * (1 - b n p)) := by
  intro T
  have h := (D.step_law hp).1
  refine ⟨?_, fun y => ⟨h.1 y, sum_row_of_mem_rowStochastic h y⟩,
    fun y => ⟨D.kernel_nn hp y, D.kernel_sum hp y⟩, ?_⟩
  · intro y x
    let z : State n := fun _ => false
    let mask (x : State n) : State n := fun i => y i ^^ x i
    let w (γ : State n) : ℝ := ∏ i, if γ i then p else 1 - p
    have he (γ : State n) : mask γ = x ↔ γ = mask x := by
      have hinv (u : State n) : mask (mask u) = u := by
        funext i
        simp [mask]
      exact ⟨fun h => (hinv γ).symm.trans (congrArg mask h), fun h => h ▸ hinv x⟩
    have hz : mask z = y := by funext i; simp [mask, z]
    have h0 : z = mask x ↔ y = x := by rw [← he, hz]
    have hw : w z = b n p := by simp [z, b, w]
    have hx : w (mask x) = p ^ hammingDist y x * (1 - p) ^ (n - hammingDist y x) := by
      rw [← bit_product]
      exact prod_congr rfl fun i _ => by cases hy : y i <;> cases hx : x i <;> simp [mask, hy, hx]
    have hs (γ : State n) :
        (if (if γ = z then D.f y else mask γ) = x then w γ else 0) =
          (if γ = z then (if D.f y = x then b n p else 0) else 0) +
          (if γ = mask x then (if y = x then 0 else w γ) else 0) := by
      by_cases hg : γ = z
      · subst γ
        by_cases hy : y = x <;> simp [hw, h0, hy]
      · by_cases hy : y = x
        · have hne : γ ≠ mask x := fun h => hg (h.trans (h0.mpr hy).symm)
          simp only [hg, ↓reduceIte, he, hne, add_zero]
        · simp [hg, he, hy]
    change (∑ γ, if (if γ = z then D.f y else mask γ) = x then w γ else 0) = T y x
    simp_rw [hs, sum_add_distrib]
    unfold T
    rw [D.flip_weight hp]
    by_cases hy : y = x <;> simp [hx, hy, b]
  · intro π hs i y
    by_cases hy : D.basin y = i
    · simp only [cond, hy, ↓reduceIte]
      exact (mul_div_mul_right _ _ (sub_pos.mpr (D.no_flip hp).2).ne').symm
    · simp [cond, hy]

/-- **Stationary basin and attractor probabilities.** For a Boolean map on at least one
bit, suppose its basins, cycles and hitting depths are given as in `Dynamics`. At every
flip rate $0<p<1$ there is a unique stationary law. Every basin has strictly positive mass.
The basin masses form a stationary probability vector for the stochastic jump matrix at
perturbation times. Weighting the same jumps by the probability of reaching the destination
cycle before the next perturbation gives the cycle masses.

As $p$ decreases to zero the conditional law in each basin tends to the uniform law on
its cycle. Replacing only the within-basin laws by these uniform laws gives errors tending
to zero in the jump matrix and in each discounted cycle prediction. The latter retains
the actual stationary basin masses at each $p$, not masses recomputed from the approximate
jump matrix. No positive lower bound on a basin's limiting mass is required.

Source: Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network
models", Current Genomics 10 (2009), 511–525, Section 3.2.1 (Eqs. (9)–(19), Theorems 1–2,
Lemmas 1–3) and Section 3.2.2, <https://doi.org/10.2174/138920209789208237> (PMC2808677).
(not read; unverified)

Source: M. Brun, E. R. Dougherty, I. Shmulevich, "Steady-state probabilities for attractors
in probabilistic Boolean networks", Signal Processing 85 (2005), 1993–2013.
(not read; unverified) -/
theorem attractors :
  (∀ p ∈ Set.Ioo (0:ℝ) 1, ∃! π, D.stationary p π) ∧
  (∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ π, D.stationary p π → D.balance p π) ∧
  ∀ π : ℝ → State n → ℝ, (∀ p ∈ Set.Ioo (0:ℝ) 1, D.stationary p (π p)) →
    (∀ i y, Tendsto (fun p => D.cond (π p) i y) (𝓝[>] 0) (𝓝 (D.uniform i y))) ∧
    (∀ i k, Tendsto (fun p => D.jump p (D.cond (π p)) i k false -
      D.jump p D.uniform i k false) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ k, Tendsto (fun p => (∑ x ∈ D.cycle k, π p x) -
      ∑ i, D.mass (π p) i * D.jump p D.uniform i k true) (𝓝[>] 0) (𝓝 0) := by
  exact ⟨fun _ hp => D.unique_law hp, fun _ hp _ hs => exact_balance hp hs,
    fun _ hμ => ⟨conditional_limit hμ, fun i k => jump_error hμ i k false, attractor_error hμ⟩⟩

end Dynamics
end FlipBasins
