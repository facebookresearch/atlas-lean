/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.Replicator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Clone fitness under the mean-spacing approximation

`WantedExt.Biology.CloneFitnessWanted.position` and
`WantedExt.Biology.CloneFitnessWanted.Compatible` describe chronological mutation orders.
`WantedExt.Biology.CloneFitnessWanted.ancestors`,
`WantedExt.Biology.CloneFitnessWanted.birthTime`, and
`WantedExt.Biology.CloneFitnessWanted.fitnessEstimate` define the ancestral closed form.
`WantedExt.Biology.CloneFitnessWanted.rateLikelihood`,
`WantedExt.Biology.CloneFitnessWanted.nextTime`,
`WantedExt.Biology.CloneFitnessWanted.twoClonePath`, and
`WantedExt.Biology.CloneFitnessWanted.HeuristicFit` specify the mean-spacing fit, with
auxiliary two-clone trajectories that ignore later birth discontinuities.
`WantedExt.Biology.CloneFitnessWanted.beforeBirth` and
`WantedExt.Biology.CloneFitnessWanted.IntervalModel` describe interval-local replicator
solutions with birth resets. `WantedExt.Biology.CloneFitnessWanted.mutationLikelihood` and
`WantedExt.Biology.CloneFitnessWanted.mutationLogLikelihood` give the residual objectives.

## Main results

`WantedExt.Biology.CloneFitnessWanted.heuristicFit_iff_closedForm` characterizes the fit for a
mutation order compatible with a finite rooted mutation tree: every parent precedes its child.
It assumes at least one mutation, positive counts, positive mean and standard deviation, and a
birth fraction strictly between zero and one. It proves normal-clone
normalization, positive remaining durations, ancestor precedence, positive parent abundances,
and the logarithm identity and existence of a maximum for the residual objectives, assuming
interval models for every compatible order.

## References

P. Skums, V. Tsyvina and A. Zelikovsky, "Inference of clonal selection in cancer populations
using single-cell sequencing data", Bioinformatics 35 (2019), i398–i407, Eqs. (2)–(13) and
Proposition 1, https://doi.org/10.1093/bioinformatics/btz392.
-/

@[expose] public section

namespace WantedExt.Biology.CloneFitnessWanted

open MathlibExt.Biology.Dynamics.Replicator
open scoped BigOperators

/-- Mutation indices `i : Fin n` denote clones `i.succ`; `μ i` is the zero-based position,
so the paper's position is `μ i + 1`. The normal clone has position zero. -/
def position {n : ℕ} (μ : Equiv.Perm (Fin n)) : Fin (n + 1) → ℕ :=
  Fin.cases 0 (fun i => (μ i).val + 1)

/-- Every mutation's parent precedes it. -/
def Compatible {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, position μ (p i.succ) < position μ i.succ

/-- Non-normal ancestors, including the current clone, along its parent chain. -/
noncomputable def ancestors {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (i : Fin (n + 1)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => ∃ k ≤ n, (p^[k]) i = j.succ)

/-- Mean-spacing birth times: the `k`-th birth in the order `μ` is at time `(k - 1)/θ`, so the
first mutation is at time zero. -/
noncomputable def birthTime {n : ℕ} (μ : Equiv.Perm (Fin n)) (θ : ℝ)
    (i : Fin n) : ℝ :=
  ((position μ i.succ : ℝ) - 1) / θ

/-- The ancestral fitness estimate `f_i = 1 - θ ∑_j log((ε/(1-ε)) a_{p_j}/a_j) / (n - μ_j + 1)`,
summed over the non-normal ancestors `j` of `i` (`i` included), where `μ_j` is the position of `j`
and `p_j` its parent; the normal clone gets `1`. Skums, Tsyvina and Zelikovsky (2019, Eq. (8))
define it for `θ > 0`, `0 < ε < 1`, positive abundances and an order agreeing with the tree;
elsewhere `log x` means `log |x|`, `log 0 = 0` and `x / 0 = 0`. -/
noncomputable def fitnessEstimate {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (θ ε : ℝ) (a : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) : ℝ :=
  1 - θ * ∑ j ∈ ancestors p i,
    Real.log (ε / (1 - ε) * ((a (p j.succ) : ℝ) / (a j.succ : ℝ))) /
      ((n : ℝ) - (position μ j.succ : ℝ) + 1)

/-- The product of the normal densities with mean `θ` and standard deviation `ν` (variance
`ν²`) at the rates `rᵢ`: the likelihood of independent normal rates. -/
noncomputable def rateLikelihood {n : ℕ} (θ ν : ℝ) (r : Fin n → ℝ) : ℝ :=
  ∏ i, ProbabilityTheory.gaussianPDFReal θ ⟨ν ^ 2, sq_nonneg ν⟩ (r i)

/-- The next chronological birth time, or sampling time after the final birth. -/
noncomputable def nextTime {n : ℕ} (μ : Equiv.Perm (Fin n)) (t : Fin n → ℝ)
    (τ : ℝ) (i : Fin n) : ℝ :=
  if h : (μ i).val + 1 < n then t (μ.symm ⟨(μ i).val + 1, h⟩) else τ

/-- Shares of a child and its parent under the two-type replicator equation with constant
fitnesses `u` (child) and `v` (parent), starting from child share `ε`: the child's share at time
`t` is `ε e^{ut} / ((1-ε) e^{vt} + ε e^{ut})` and the parent's is the rest (Eq. (11) of the
source, for `0 < ε < 1`). Later births are ignored. -/
noncomputable def twoClonePath (ε u v : ℝ) (t : ℝ) (b : Bool) : ℝ :=
  let child := ε * Real.exp (u * t)
  let parent := (1 - ε) * Real.exp (v * t)
  if b then child / (parent + child) else parent / (parent + child)

/-- The mean-spacing fitting conditions: positive rates that maximize the normal rate
likelihood, the first birth at time zero, each interval to the next birth (or to the sampling
time `τ`) equal to its Poisson mean `1/rᵢ`, normal fitness one, and each observed child share
`a_i/(a_i + a_{p_i})` fitted at time `τ - tᵢ` by the two-clone shares, which solve the replicator
equation. No Poisson probability at a nonintegral mean is asserted. -/
def HeuristicFit {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (θ ν ε : ℝ) (a : Fin (n + 1) → ℕ)
    (r t : Fin n → ℝ) (τ : ℝ) (f : Fin (n + 1) → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ IsMaxOn (rateLikelihood θ ν) Set.univ r ∧
  (∀ i, (μ i).val = 0 → t i = 0) ∧
  (∀ i, nextTime μ t τ i - t i = 1 / r i) ∧ f 0 = 1 ∧
  ∀ i : Fin n,
    IsSolution (fun _ b => if b then f i.succ else f (p i.succ))
      (twoClonePath ε (f i.succ) (f (p i.succ))) ∧
    twoClonePath ε (f i.succ) (f (p i.succ)) (τ - t i) true =
      (a i.succ : ℝ) / ((a i.succ : ℝ) + (a (p i.succ) : ℝ))

/-- The state just before the birth of mutation `i`: the all-normal state before the first
birth, otherwise the trajectory after the previous birth at local time `1/θ`, where `z k` is the
trajectory after the `k`-th birth in local time. -/
noncomputable def beforeBirth {n : ℕ} (μ : Equiv.Perm (Fin n)) (θ : ℝ)
    (z : Fin n → ℝ → Fin (n + 1) → ℝ) (i : Fin n) (j : Fin (n + 1)) : ℝ :=
  if (μ i).val = 0 then
    if j = 0 then 1 else 0
  else z ⟨(μ i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (μ i).isLt⟩ (1 / θ) j

/-- Constant-fitness interval solutions with mutation resets: each `z k` solves the replicator
equation with fitnesses `f`, and at each birth a fraction `ε` of the parent's abundance just before
it becomes the child, the parent keeping `1 - ε`. Different intervals are not glued
differentiably. -/
def IntervalModel {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (θ ε : ℝ) (f : Fin (n + 1) → ℝ)
    (z : Fin n → ℝ → Fin (n + 1) → ℝ) : Prop :=
  (∀ k, IsSolution (fun _ => f) (z k)) ∧
  ∀ (i : Fin n) (j : Fin (n + 1)),
    z (μ i) 0 j =
      if j = i.succ then ε * beforeBirth μ θ z i (p i.succ)
      else if j = p i.succ then (1 - ε) * beforeBirth μ θ z i j
      else beforeBirth μ θ z i j

/-- The product over the mutations of the parent's abundance just before each birth, read from
`z`: the all-normal state before the first birth, otherwise the previous trajectory at local time
`1/θ`. For the interval model at the times of Eq. (7) and the fitnesses of Eq. (8), this is the
source's mutation likelihood, a factor of Eq. (4). -/
noncomputable def mutationLikelihood {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (θ : ℝ) (z : Fin n → ℝ → Fin (n + 1) → ℝ) : ℝ :=
  ∏ i, beforeBirth μ θ z i (p i.succ)

/-- The sum over the mutations of the logarithm of the parent's abundance just before each
birth, read from `z` as in `mutationLikelihood`. For the interval model at the times of Eq. (7)
and the fitnesses of Eq. (8), this is Eq. (13) of the source. -/
noncomputable def mutationLogLikelihood {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (θ : ℝ) (z : Fin n → ℝ → Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, Real.log (beforeBirth μ θ z i (p i.succ))

private theorem position_zero {n : ℕ} (μ : Equiv.Perm (Fin n)) : position μ 0 = 0 := rfl

private theorem position_succ {n : ℕ} (μ : Equiv.Perm (Fin n)) (i : Fin n) :
    position μ i.succ = (μ i).val + 1 := rfl

private theorem position_pos {n : ℕ} (μ : Equiv.Perm (Fin n))
    (i : Fin (n + 1)) (hi : i ≠ 0) : 0 < position μ i := by
  cases i using Fin.cases with
  | zero => exact False.elim (hi rfl)
  | succ i => exact Nat.succ_pos _

private theorem parent_position_le {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp₀ : p 0 = 0) (μ : Equiv.Perm (Fin n)) (hμ : Compatible p μ)
    (i : Fin (n + 1)) : position μ (p i) ≤ position μ i := by
  cases i using Fin.cases with
  | zero => simp [hp₀, position_zero]
  | succ i => exact (hμ i).le

private theorem iterate_position_le {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp₀ : p 0 = 0) (μ : Equiv.Perm (Fin n)) (hμ : Compatible p μ)
    (i : Fin (n + 1)) (k : ℕ) : position μ ((p^[k]) i) ≤ position μ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (parent_position_le p hp₀ μ hμ _).trans ih

private theorem ancestor_precedence {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp₀ : p 0 = 0) (μ : Equiv.Perm (Fin n)) (hμ : Compatible p μ)
    (i j : Fin n) (hj : j ∈ ancestors p i.succ) (hne : j ≠ i) :
    position μ j.succ < position μ i.succ := by
  classical
  obtain ⟨k, _, hk⟩ := (Finset.mem_filter.mp hj).2
  cases k with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hk
    exact False.elim (hne (Fin.succ_injective n hk.symm))
  | succ k =>
    rw [Function.iterate_succ_apply] at hk
    rw [← hk]
    exact (iterate_position_le p hp₀ μ hμ _ k).trans_lt (hμ i)

private theorem compatible_iff_ancestors {n : ℕ} (hn : 0 < n)
    (p : Fin (n + 1) → Fin (n + 1)) (hp₀ : p 0 = 0)
    (hroot : ∀ i, (p^[n]) i = 0) (ρ : Equiv.Perm (Fin n)) :
    Compatible p ρ ↔ ∀ i j : Fin n, j ∈ ancestors p i.succ → j ≠ i →
      position ρ j.succ < position ρ i.succ := by
  classical
  refine ⟨fun h => ancestor_precedence p hp₀ ρ h, fun h i => ?_⟩
  have hne : p i.succ ≠ i.succ := by
    intro heq
    have := Function.iterate_fixed heq n
    rw [hroot] at this
    exact Fin.succ_ne_zero i this.symm
  generalize heq : p i.succ = j
  cases j using Fin.cases with
  | zero => exact position_pos ρ i.succ (Fin.succ_ne_zero i)
  | succ j =>
    apply h i j
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, hn, by simpa using heq⟩
    · intro hji
      subst j
      exact hne heq

private theorem ancestors_zero {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp₀ : p 0 = 0) : ancestors p 0 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨k, _, hk⟩ := (Finset.mem_filter.mp hj).2
  rw [Function.iterate_fixed hp₀ k] at hk
  exact Fin.succ_ne_zero j hk.symm

private theorem fitness_zero {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp₀ : p 0 = 0) (μ : Equiv.Perm (Fin n)) (θ ε : ℝ) (a : Fin (n + 1) → ℕ) :
    fitnessEstimate p μ θ ε a 0 = 1 := by
  simp [fitnessEstimate, ancestors_zero p hp₀]

private theorem duration {n : ℕ} (μ : Equiv.Perm (Fin n)) (θ : ℝ)
    (hθ : 0 < θ) (i : Fin n) :
    (n : ℝ) / θ - birthTime μ θ i =
      ((n : ℝ) - (position μ i.succ : ℝ) + 1) / θ ∧
    0 < (n : ℝ) / θ - birthTime μ θ i := by
  have hpos : 0 < (n : ℝ) - (position μ i.succ : ℝ) + 1 := by
    simp only [position_succ, Nat.cast_add, Nat.cast_one]
    exact_mod_cast (by omega : 0 < (n : ℤ) - ((μ i).val + 1) + 1)
  have heq : (n : ℝ) / θ - birthTime μ θ i =
      ((n : ℝ) - (position μ i.succ : ℝ) + 1) / θ := by
    unfold birthTime
    ring
  exact ⟨heq, heq ▸ div_pos hpos hθ⟩

private theorem ancestors_parent {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hroot : ∀ i, (p^[n]) i = 0) (i : Fin n) :
    ancestors p i.succ = insert i (ancestors p (p i.succ)) := by
  classical
  ext j
  simp only [ancestors, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨k, hk, heq⟩
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at heq
      exact Or.inl (Fin.succ_injective n heq.symm)
    | succ k =>
      exact Or.inr ⟨k, by omega, by simpa only [Function.iterate_succ_apply] using heq⟩
  · rintro (rfl | ⟨k, hk, heq⟩)
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · have hkn : k < n := by
        by_contra h
        have hkeq : k = n := by omega
        subst k
        rw [hroot] at heq
        exact Fin.succ_ne_zero j heq.symm
      exact ⟨k + 1, by omega, by simpa only [Function.iterate_succ_apply] using heq⟩

private theorem self_not_ancestor_parent {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp₀ : p 0 = 0) (μ : Equiv.Perm (Fin n)) (hμ : Compatible p μ) (i : Fin n) :
    i ∉ ancestors p (p i.succ) := by
  classical
  intro hi
  obtain ⟨k, _, hk⟩ := (Finset.mem_filter.mp hi).2
  have h := (iterate_position_le p hp₀ μ hμ (p i.succ) k).trans_lt (hμ i)
  rw [hk] at h
  exact (lt_irrefl _) h

private theorem fitness_edge {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp₀ : p 0 = 0) (hroot : ∀ i, (p^[n]) i = 0)
    (μ : Equiv.Perm (Fin n)) (hμ : Compatible p μ) (θ ε : ℝ)
    (a : Fin (n + 1) → ℕ) (i : Fin n) :
    fitnessEstimate p μ θ ε a i.succ - fitnessEstimate p μ θ ε a (p i.succ) =
      -θ * (Real.log (ε / (1 - ε) * ((a (p i.succ) : ℝ) / (a i.succ : ℝ))) /
        ((n : ℝ) - (position μ i.succ : ℝ) + 1)) := by
  classical
  simp only [fitnessEstimate, ancestors_parent p hroot i,
    Finset.sum_insert (self_not_ancestor_parent p hp₀ μ hμ i)]
  ring

private theorem gaussian_le_mean (θ ν x : ℝ) (hν : 0 < ν) :
    ProbabilityTheory.gaussianPDFReal θ ⟨ν ^ 2, sq_nonneg ν⟩ x ≤
      ProbabilityTheory.gaussianPDFReal θ ⟨ν ^ 2, sq_nonneg ν⟩ θ := by
  unfold ProbabilityTheory.gaussianPDFReal
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), neg_zero,
    zero_div, Real.exp_zero, mul_one]
  have he : Real.exp (-(x - θ) ^ 2 / (2 * ν ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  exact mul_le_of_le_one_right (by positivity) he

private theorem gaussian_lt_mean (θ ν x : ℝ) (hν : 0 < ν) (hx : x ≠ θ) :
    ProbabilityTheory.gaussianPDFReal θ ⟨ν ^ 2, sq_nonneg ν⟩ x <
      ProbabilityTheory.gaussianPDFReal θ ⟨ν ^ 2, sq_nonneg ν⟩ θ := by
  unfold ProbabilityTheory.gaussianPDFReal
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), neg_zero,
    zero_div, Real.exp_zero, mul_one]
  have he : Real.exp (-(x - θ) ^ 2 / (2 * ν ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero
      (sub_ne_zero.mpr hx))) (by positivity))
  change (Real.sqrt (2 * Real.pi * ν ^ 2))⁻¹ * _ < (Real.sqrt (2 * Real.pi * ν ^ 2))⁻¹
  exact mul_lt_of_lt_one_right (by positivity) he

private theorem gaussian_pos (θ ν x : ℝ) (hν : 0 < ν) :
    0 < ProbabilityTheory.gaussianPDFReal θ ⟨ν ^ 2, sq_nonneg ν⟩ x := by
  apply ProbabilityTheory.gaussianPDFReal_pos
  intro hv
  have heq := congrArg (fun v : NNReal => (v : ℝ)) hv
  change ν ^ 2 = 0 at heq
  nlinarith

private theorem rate_max_iff {n : ℕ} (θ ν : ℝ) (hν : 0 < ν) (r : Fin n → ℝ) :
    IsMaxOn (rateLikelihood θ ν) Set.univ r ↔ r = fun _ => θ := by
  classical
  have hle : ∀ s : Fin n → ℝ, rateLikelihood θ ν s ≤ rateLikelihood θ ν (fun _ => θ) :=
    fun s => Finset.prod_le_prod₀ (fun i _ => (gaussian_pos θ ν (s i) hν).le)
      (fun i _ => gaussian_le_mean θ ν (s i) hν)
  refine ⟨fun hr => ?_, fun heq => heq ▸ fun s _ => hle s⟩
  ext i
  by_contra hi
  have hlt : rateLikelihood θ ν r < rateLikelihood θ ν (fun _ => θ) :=
    Finset.prod_lt_prod₀ (fun j _ => gaussian_pos θ ν (r j) hν)
      (fun j _ => gaussian_le_mean θ ν (r j) hν)
      ⟨i, Finset.mem_univ _, gaussian_lt_mean θ ν (r i) hν hi⟩
  exact (not_lt_of_ge (hr (Set.mem_univ _))) hlt

private theorem birthTime_eq {n : ℕ} (μ : Equiv.Perm (Fin n)) (θ : ℝ) (i : Fin n) :
    birthTime μ θ i = ((μ i).val : ℝ) / θ := by
  simp [birthTime, position_succ]

private theorem times_iff {n : ℕ} (hn : 0 < n) (μ : Equiv.Perm (Fin n))
    (θ : ℝ) (t : Fin n → ℝ) (τ : ℝ) :
    ((∀ i, (μ i).val = 0 → t i = 0) ∧
      (∀ i, nextTime μ t τ i - t i = 1 / θ)) ↔
      t = birthTime μ θ ∧ τ = (n : ℝ) / θ := by
  constructor
  · rintro ⟨hfirst, hnext⟩
    have ht : ∀ k (hk : k < n), t (μ.symm ⟨k, hk⟩) = (k : ℝ) / θ := by
      intro k
      induction k with
      | zero =>
        intro hk
        simpa using hfirst (μ.symm ⟨0, hk⟩) (by simp)
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hs := hnext (μ.symm ⟨k, by omega⟩)
        simp only [nextTime, Equiv.apply_symm_apply] at hs
        rw [dite_eq_left hk] at hs
        simp only [Nat.cast_add, Nat.cast_one]
        rw [hprev] at hs
        linarith [show ((k : ℝ) + 1) / θ = (k : ℝ) / θ + 1 / θ by ring]
    have hteq : t = birthTime μ θ := by
      ext i
      simpa [birthTime_eq] using ht (μ i).val (μ i).isLt
    refine ⟨hteq, ?_⟩
    have hs := hnext (μ.symm ⟨n - 1, by omega⟩)
    simp only [nextTime, Equiv.apply_symm_apply] at hs
    rw [dite_eq_right (by omega), ht] at hs
    have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n = n - 1 + 1 by omega)
    rw [hcast]
    linarith [show (((n - 1 : ℕ) : ℝ) + 1) / θ =
      ((n - 1 : ℕ) : ℝ) / θ + 1 / θ by ring]
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun i hi => by simp [birthTime_eq, hi], fun i => ?_⟩
    unfold nextTime
    split_ifs with hi
    · simp only [birthTime_eq, Equiv.apply_symm_apply, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [birthTime_eq]
      have hlast : (μ i).val + 1 = n := by omega
      have hcast : (n : ℝ) = ((μ i).val : ℝ) + 1 := by exact_mod_cast hlast.symm
      rw [hcast]
      ring

private theorem twoClone_solution (ε u v : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    IsSolution (fun _ b => if b then u else v) (twoClonePath ε u v) := by
  refine ⟨fun b t _ => ?_⟩
  have hc := (((hasDerivAt_id' t).const_mul u).exp).const_mul ε
  have hp := (((hasDerivAt_id' t).const_mul v).exp).const_mul (1 - ε)
  have hd : (1 - ε) * Real.exp (v * t) + ε * Real.exp (u * t) ≠ 0 := by
    exact (add_pos (mul_pos (sub_pos.mpr hε₁) (Real.exp_pos _))
      (mul_pos hε₀ (Real.exp_pos _))).ne'
  cases b
  · convert hp.div (hp.add hc) hd using 1
    · rfl
    · simp only [twoClonePath, meanFitness, Fintype.sum_bool, Bool.false_eq_true,
        ite_false, ite_true, Pi.add_apply]
      field_simp
      ring
  · convert hc.div (hp.add hc) hd using 1
    · rfl
    · simp only [twoClonePath, meanFitness, Fintype.sum_bool, Bool.false_eq_true,
        ite_false, ite_true, Pi.add_apply]
      field_simp
      ring

private theorem twoClone_share_iff (ε u v D A B : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hA : 0 < A) (hB : 0 < B) :
    twoClonePath ε u v D true = A / (A + B) ↔
      (v - u) * D = Real.log (ε / (1 - ε) * (B / A)) := by
  have hd : (1 - ε) * Real.exp (v * D) + ε * Real.exp (u * D) ≠ 0 :=
    (add_pos (mul_pos (sub_pos.mpr hε₁) (Real.exp_pos _))
      (mul_pos hε₀ (Real.exp_pos _))).ne'
  have hr : 0 < ε / (1 - ε) * (B / A) :=
    mul_pos (div_pos hε₀ (sub_pos.mpr hε₁)) (div_pos hB hA)
  have he : twoClonePath ε u v D true = A / (A + B) ↔
      Real.exp ((v - u) * D) = ε / (1 - ε) * (B / A) := by
    rw [show (v - u) * D = v * D - u * D by ring, Real.exp_sub]
    simp only [twoClonePath, ite_true]
    field_simp [hd, (add_pos hA hB).ne', hA.ne', (sub_pos.mpr hε₁).ne', Real.exp_ne_zero]
    constructor <;> intro h <;> nlinarith [h]
  rw [he]
  constructor
  · intro h
    simpa using congrArg Real.log h
  · intro h
    simpa [Real.exp_log hr] using congrArg Real.exp h

private theorem position_injective {n : ℕ} (μ : Equiv.Perm (Fin n)) :
    Function.Injective (position μ) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => simp [position_zero, position_succ] at hij
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [position_zero, position_succ] at hij
    | succ j =>
      congr 1
      apply μ.injective
      apply Fin.ext
      exact Nat.add_right_cancel hij

private theorem beforeBirth_pos {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (hμ : Compatible p μ) (θ ε : ℝ)
    (hθ : 0 < θ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (f : Fin (n + 1) → ℝ) (z : Fin n → ℝ → Fin (n + 1) → ℝ)
    (hz : IntervalModel p μ θ ε f z) :
    ∀ i, 0 < beforeBirth μ θ z i (p i.succ) := by
  have H : ∀ k (hk : k < n) (j : Fin (n + 1)), position μ j ≤ k →
      0 < beforeBirth μ θ z (μ.symm ⟨k, hk⟩) j := by
    intro k
    induction k with
    | zero =>
      intro hk j hj
      have hj₀ : j = 0 := by
        apply position_injective μ
        exact Nat.eq_zero_of_le_zero hj
      simp [beforeBirth, hj₀]
    | succ k ih =>
      intro hk j hj
      let prev : Fin n := ⟨k, by omega⟩
      let i : Fin n := μ.symm prev
      have hi : μ i = prev := μ.apply_symm_apply prev
      have hchild : position μ i.succ = k + 1 := by simp [position_succ, hi, prev]
      have hparent : position μ (p i.succ) ≤ k := by
        have := hμ i
        rw [hchild] at this
        omega
      have hb : ∀ l : Fin (n + 1), position μ l ≤ k + 1 → 0 < z prev 0 l := by
        intro l hl
        rw [← hi, hz.2 i l]
        split_ifs with hc hp
        · exact mul_pos hε₀ (ih prev.isLt _ hparent)
        · subst l
          exact mul_pos (sub_pos.mpr hε₁) (ih prev.isLt _ hparent)
        · apply ih prev.isLt
          have hne : position μ l ≠ k + 1 := by
            intro heq
            exact hc (position_injective μ (heq.trans hchild.symm))
          omega
      have hpos := (hz.1 prev).pos_of_pos continuous_const (hb j hj)
        (one_div_pos.mpr hθ).le
      simpa [beforeBirth, Equiv.apply_symm_apply, prev] using hpos
  intro i
  have hp : position μ (p i.succ) ≤ (μ i).val := by
    have := hμ i
    simp only [position_succ] at this
    omega
  simpa using H (μ i).val (μ i).isLt (p i.succ) hp

private theorem residual_log {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (θ : ℝ) (z : Fin n → ℝ → Fin (n + 1) → ℝ)
    (hz : ∀ i, 0 < beforeBirth μ θ z i (p i.succ)) :
    mutationLogLikelihood p μ θ z = Real.log (mutationLikelihood p μ θ z) := by
  exact (Real.log_prod (fun i _ => (hz i).ne')).symm

private theorem residual_max {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (hμ : Compatible p μ) (θ : ℝ)
    (Z : Equiv.Perm (Fin n) → Fin n → ℝ → Fin (n + 1) → ℝ)
    (hpos : ∀ ρ, Compatible p ρ → ∀ i, 0 < beforeBirth ρ θ (Z ρ) i (p i.succ)) :
    ∃ ρ, Compatible p ρ ∧
      IsMaxOn (fun κ => mutationLogLikelihood p κ θ (Z κ)) {κ | Compatible p κ} ρ ∧
      IsMaxOn (fun κ => mutationLikelihood p κ θ (Z κ)) {κ | Compatible p κ} ρ := by
  classical
  let s : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (Compatible p)
  obtain ⟨ρ, hρ, hmax⟩ := s.exists_max_image
    (fun κ => mutationLikelihood p κ θ (Z κ))
    ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ⟩⟩
  have hc : Compatible p ρ := (Finset.mem_filter.mp hρ).2
  refine ⟨ρ, hc, fun κ hκ => ?_, fun κ hκ => ?_⟩
  · change mutationLogLikelihood p κ θ (Z κ) ≤ mutationLogLikelihood p ρ θ (Z ρ)
    rw [residual_log p κ θ (Z κ) (hpos κ hκ), residual_log p ρ θ (Z ρ) (hpos ρ hc)]
    exact Real.log_le_log (Finset.prod_pos (fun i _ => hpos κ hκ i))
      (hmax κ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hκ⟩))
  · exact hmax κ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hκ⟩)

private theorem fitness_unique {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp₀ : p 0 = 0) (μ : Equiv.Perm (Fin n)) (hμ : Compatible p μ)
    (θ ε : ℝ) (a : Fin (n + 1) → ℕ) (f : Fin (n + 1) → ℝ)
    (hf₀ : f 0 = 1)
    (hedge : ∀ i : Fin n, f i.succ - f (p i.succ) =
      fitnessEstimate p μ θ ε a i.succ - fitnessEstimate p μ θ ε a (p i.succ)) :
    f = fitnessEstimate p μ θ ε a := by
  have H : ∀ k (j : Fin (n + 1)), position μ j = k → f j = fitnessEstimate p μ θ ε a j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j hj
      cases j using Fin.cases with
      | zero => exact hf₀.trans (fitness_zero p hp₀ μ θ ε a).symm
      | succ j =>
        have hp : position μ (p j.succ) < k := by simpa [hj] using hμ j
        have heq := ih _ hp (p j.succ) rfl
        linarith [hedge j]
  ext j
  exact H (position μ j) j rfl

private theorem fit_iff {n : ℕ} (hn : 0 < n)
    (p : Fin (n + 1) → Fin (n + 1)) (hp₀ : p 0 = 0)
    (hroot : ∀ i, (p^[n]) i = 0) (μ : Equiv.Perm (Fin n)) (hμ : Compatible p μ)
    (θ ν ε : ℝ) (hθ : 0 < θ) (hν : 0 < ν) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (r t : Fin n → ℝ) (τ : ℝ) (f : Fin (n + 1) → ℝ) :
    HeuristicFit p μ θ ν ε a r t τ f ↔
      r = (fun _ => θ) ∧ t = birthTime μ θ ∧ τ = (n : ℝ) / θ ∧
        f = fitnessEstimate p μ θ ε a := by
  have hcounts : ∀ i, (0 : ℝ) < a i := fun i => Nat.cast_pos.mpr (ha i)
  have hnum : ∀ i : Fin n, 0 < (n : ℝ) - (position μ i.succ : ℝ) + 1 := by
    intro i
    have hd := (duration μ θ hθ i).2
    rw [(duration μ θ hθ i).1] at hd
    exact (div_pos_iff_of_pos_right hθ).mp hd
  constructor
  · rintro ⟨_, hmax, hfirst, hnext, hf₀, hshare⟩
    have hr := (rate_max_iff θ ν hν r).mp hmax
    subst r
    obtain ⟨rfl, rfl⟩ := (times_iff hn μ θ t τ).mp ⟨hfirst, hnext⟩
    refine ⟨rfl, rfl, rfl, fitness_unique p hp₀ μ hμ θ ε a f hf₀ (fun i => ?_)⟩
    have he := (twoClone_share_iff ε (f i.succ) (f (p i.succ))
      ((n : ℝ) / θ - birthTime μ θ i) (a i.succ) (a (p i.succ))
      hε₀ hε₁ (hcounts _) (hcounts _)).mp (hshare i).2
    rw [(duration μ θ hθ i).1] at he
    rw [fitness_edge p hp₀ hroot μ hμ θ ε a i]
    field_simp [hθ.ne', (hnum i).ne'] at he ⊢
    nlinarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hfirst, hnext⟩ := (times_iff hn μ θ (birthTime μ θ) ((n : ℝ) / θ)).mpr ⟨rfl, rfl⟩
    refine ⟨fun _ => hθ, (rate_max_iff θ ν hν _).mpr rfl, hfirst, hnext,
      fitness_zero p hp₀ μ θ ε a, fun i => ⟨twoClone_solution ε _ _ hε₀ hε₁, ?_⟩⟩
    apply (twoClone_share_iff ε _ _ _ (a i.succ) (a (p i.succ))
      hε₀ hε₁ (hcounts _) (hcounts _)).mpr
    rw [← neg_sub (fitnessEstimate p μ θ ε a i.succ), fitness_edge p hp₀ hroot μ hμ θ ε a i,
      (duration μ θ hθ i).1]
    field_simp [hθ.ne', (hnum i).ne']

/-- **Closed-form clone fitness from a compatible mutation order, under the mean-spacing
approximation (Proposition 1).** On a finite rooted mutation tree with at least one mutation,
positive observed counts, `θ,ν > 0`, and `0 < ε < 1`, the heuristic fitting conditions uniquely
give rates `θ`, birth times `μ i/θ`, sampling time `n/θ`, and the ancestral logarithmic
fitness formula `fitnessEstimate`, normalized by `f₀ = 1`. Ancestors include the clone itself.
The remaining durations are positive. The residual mutation likelihood is evaluated with
these fitnesses and times in interval-local replicator dynamics with birth resets; its
logarithm is Eq. (13), and a maximum over compatible orders exists. Compatibility is exactly
the ancestor precedence constraint for a single machine with equal-duration slots.

The counts are fixed observations from the source's multinomial sampling model. The source's
time likelihood is a product of Poisson factors with means `1/rᵢ`; the heuristic replaces
intervals by those means, and maximizes the independent normal rate density. A Poisson mean
need not be in its support or maximize its mass. The abundance fit uses auxiliary two-clone
paths and ignores discontinuities from later births. Accordingly this statement characterizes
the heuristic, and makes no assertion that it maximizes the original joint likelihood.

Source: P. Skums, V. Tsyvina and A. Zelikovsky, "Inference of clonal selection in cancer
populations using single-cell sequencing data", Bioinformatics 35 (2019), i398–i407,
Eqs. (2)–(13) and Proposition 1, https://doi.org/10.1093/bioinformatics/btz392. -/
public theorem heuristicFit_iff_closedForm (n : ℕ) (hn : 0 < n)
    (p : Fin (n + 1) → Fin (n + 1)) (hp₀ : p 0 = 0)
    (hroot : ∀ i, (p^[n]) i = 0) (μ : Equiv.Perm (Fin n)) (hμ : Compatible p μ)
    (θ ν ε : ℝ) (hθ : 0 < θ) (hν : 0 < ν) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (Z : Equiv.Perm (Fin n) → Fin n → ℝ → Fin (n + 1) → ℝ)
    (hZ : ∀ ρ, Compatible p ρ →
      IntervalModel p ρ θ ε (fitnessEstimate p ρ θ ε a) (Z ρ)) :
    (∀ (r t : Fin n → ℝ) (τ : ℝ) (f : Fin (n + 1) → ℝ),
      HeuristicFit p μ θ ν ε a r t τ f ↔
        r = (fun _ => θ) ∧ t = birthTime μ θ ∧ τ = (n : ℝ) / θ ∧
          f = fitnessEstimate p μ θ ε a) ∧
    fitnessEstimate p μ θ ε a 0 = 1 ∧
    (∀ i : Fin n,
      (n : ℝ) / θ - birthTime μ θ i =
        ((n : ℝ) - (position μ i.succ : ℝ) + 1) / θ ∧
      0 < (n : ℝ) / θ - birthTime μ θ i) ∧
    (∀ ρ, Compatible p ρ ↔
      ∀ i j : Fin n, j ∈ ancestors p i.succ → j ≠ i →
        position ρ j.succ < position ρ i.succ) ∧
    (∀ ρ, Compatible p ρ →
      (∀ i, 0 < beforeBirth ρ θ (Z ρ) i (p i.succ)) ∧
      mutationLogLikelihood p ρ θ (Z ρ) = Real.log (mutationLikelihood p ρ θ (Z ρ))) ∧
    (∃ ρ, Compatible p ρ ∧
      IsMaxOn (fun κ => mutationLogLikelihood p κ θ (Z κ))
        {κ | Compatible p κ} ρ ∧
      IsMaxOn (fun κ => mutationLikelihood p κ θ (Z κ)) {κ | Compatible p κ} ρ)
    := by
  have hpos : ∀ ρ, Compatible p ρ → ∀ i, 0 < beforeBirth ρ θ (Z ρ) i (p i.succ) :=
    fun ρ hρ => beforeBirth_pos p ρ hρ θ ε hθ hε₀ hε₁ _ _ (hZ ρ hρ)
  exact ⟨fit_iff hn p hp₀ hroot μ hμ θ ν ε hθ hν hε₀ hε₁ a ha,
    fitness_zero p hp₀ μ θ ε a, duration μ θ hθ,
    compatible_iff_ancestors hn p hp₀ hroot,
    fun ρ hρ => ⟨hpos ρ hρ, residual_log p ρ θ (Z ρ) (hpos ρ hρ)⟩,
    residual_max p μ hμ θ Z hpos⟩

end WantedExt.Biology.CloneFitnessWanted
