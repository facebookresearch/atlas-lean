/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.DistinguishableSkills
import MathlibExt.InformationTheory.InformationMeasures

/-!
# Tests for how many skills the visited states can tell apart

Equal laws have information $0$, and all weights attain the capacity $0$. Two different point masses
with all the weight on the first: information $0$, the second law at relative entropy $+\infty$ from
the mixture, and the capacity not attained. One law. Three laws on two points reduced to two. A
process with two states, started in the first one, where the first state can be kept or left for a
state that keeps itself, with $\gamma = 1/2$: the deterministic stationary policies visit the states
with the laws $(1, 0)$ and $(1/2, 1/2)$, the weights $3/5$ and $2/5$ attain the capacity
$\log(5/4)$, every stationary policy is within $\log(5/4)$ of the mixture $(4/5, 1/5)$, weights on
stationary policies reduce to two deterministic ones and have information at most $\log(5/4)$; the
capacity is at most $\log 2$, and the policies of positive weight are exactly at the capacity from
the mixture. The star process with three states and $\gamma = 9/10$, where all weights on
deterministic stationary policies that attain the largest information are positive on at least three
of them, and some on exactly three. With $\gamma = 0$ all weights on deterministic stationary
policies have information $0$; with one state or one action the capacity is $0$.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.DistinguishableSkills

open Finset MeasureTheory InformationTheory InformationTheory.BlahutArimoto
open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.DistinguishableSkills

/-- Equal laws: the information is $0$ for all weights. -/
theorem information_const {X S : Type*} [Fintype X] [Fintype S] (r : PMF S) (p : PMF X) :
    information (fun _ => r) p = 0 :=
  mutualInfo_prodJoint p r

/-- Equal laws: all weights attain the capacity, which is $0$. -/
example {X S : Type*} [Fintype X] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (r : PMF S) (p : PMF X) :
    information (fun _ => r) p = capacity (fun _ : X => r) ∧ capacity (fun _ : X => r) = 0 := by
  have h := ((optimal_weights (fun _ => r) p).2.1).2 fun x => by
    rw [PMF.bind_const, klDiv_self, information_const]
    exact bot_le
  exact ⟨h, h ▸ information_const r p⟩

/-- Two different point masses on two points, with all the weight on the first: the information is
$0$, the second law is at relative entropy $+\infty$ from the mixture, and these weights do not
attain the capacity. -/
example :
    information (fun b : Bool => PMF.pure b) (PMF.pure false) = 0 ∧
      klDiv (PMF.pure true).toMeasure
        ((PMF.pure false).bind fun b : Bool => PMF.pure b).toMeasure = ⊤ ∧
      information (fun b : Bool => PMF.pure b) (PMF.pure false) ≠
        capacity (fun b : Bool => PMF.pure b) := by
  have hmix : ((PMF.pure false).bind fun b : Bool => PMF.pure b) = PMF.pure false :=
    PMF.pure_bind _ _
  have htop : klDiv (PMF.pure true).toMeasure
      ((PMF.pure false).bind fun b : Bool => PMF.pure b).toMeasure = ⊤ := by
    rw [hmix, klDiv_toMeasure_eq_top_iff]
    exact ⟨true, by simp, by simp⟩
  have h0 : information (fun b : Bool => PMF.pure b) (PMF.pure false) = 0 := by
    rw [(optimal_weights _ _).1, Fintype.sum_bool, hmix]
    simp [klDiv_self]
  refine ⟨h0, htop, fun h => ?_⟩
  have := (optimal_weights _ _).2.1.1 h true
  rw [htop] at this
  exact ENNReal.ofReal_ne_top (top_le_iff.1 this)

/-- One law, $K = 1$: the reduction does not decrease the information. -/
example {S : Type*} [Fintype S] (r : PMF S) (p : PMF Unit) :
    ∃ p' : PMF Unit, #{x | p' x ≠ 0} ≤ Fintype.card S ∧
      information (fun _ => r) p ≤ information (fun _ => r) p' := by
  obtain ⟨p', -, h, -, hi⟩ := (exists_few_laws (fun _ => r)).1 p
  exact ⟨p', h, hi⟩

/-- Three laws on two points: weights on at most two of them give the same mixture and at least the
same information. -/
example (W : Fin 3 → PMF Bool) (p : PMF (Fin 3)) :
    ∃ p' : PMF (Fin 3), (∀ x, p' x ≠ 0 → p x ≠ 0) ∧ #{x | p' x ≠ 0} ≤ 2 ∧
      p'.bind W = p.bind W ∧ information W p ≤ information W p' := by
  simpa using (exists_few_laws W).1 p

/-- Three laws on two points: some weights on at most two of them attain the largest information. -/
example (W : Fin 3 → PMF Bool) :
    ∃ p : PMF (Fin 3), #{x | p x ≠ 0} ≤ 2 ∧ information W p = capacity W := by
  simpa using (exists_few_laws W).2 ⟨0⟩

/-- A process with two states: from the first state, the first action keeps it and the second action
leads to the second state; the second state keeps itself under both actions. -/
noncomputable def twoStates : MDP Bool Bool ℝ where
  reward _ _ := 0
  prob s a s' := if s = false ∧ a = false then (if s' = false then 1 else 0)
    else (if s' = true then 1 else 0)

/-- Its transition probabilities are laws. -/
theorem twoStates_stochastic : twoStates.Stochastic := by
  refine ⟨fun s a s' => by simp only [twoStates]; split_ifs <;> norm_num, fun s a => ?_⟩
  simp only [twoStates, Fintype.sum_bool]
  split_ifs <;> simp_all

/-- The two laws $(1, 0)$ and $(1/2, 1/2)$ on the states. -/
noncomputable def twoLaws (a : Bool) : PMF Bool :=
  PMF.ofFintype (fun t => ENNReal.ofReal (if a then 1 / 2 else if t = false then 1 else 0)) (by
    rw [Fintype.sum_bool]
    cases a <;> norm_num [← ENNReal.ofReal_add, ENNReal.ofReal_one])

/-- The masses of the two laws. -/
theorem twoLaws_toReal (a t : Bool) :
    (twoLaws a t).toReal = if a then 1 / 2 else if t = false then 1 else 0 := by
  rw [twoLaws, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs <;> norm_num

/-- From the first state with $\gamma = 1/2$, a deterministic stationary policy visits the states
with the law $(1, 0)$ if it keeps the first state and $(1/2, 1/2)$ if it leaves it. -/
theorem detVisitLaw_twoStates (σ : Bool → Bool) :
    detVisitLaw twoStates (1 / 2) twoStates_stochastic (by norm_num) (by norm_num)
      (PMF.pure false) σ = twoLaws (σ false) := by
  have hker : ∀ s s', stateKernel twoStates (detPolicy σ) s s' = twoStates.prob s (σ s) s' :=
    fun s s' => by simp [stateKernel, detPolicy]
  have hval : ∀ t, chainValue (stateKernel twoStates (detPolicy σ))
      (isRowStochastic_stateKernel twoStates_stochastic (isRowStochastic_detPolicy σ)) (1 / 2)
      (by norm_num) (by norm_num) (indicatorReward t) false =
        if σ false then 1 else 2 * indicatorReward t false := fun t => by
    have hP := isRowStochastic_stateKernel twoStates_stochastic (isRowStochastic_detPolicy σ)
    have h := eq_chainValue hP (γ := 1 / 2) (by norm_num) (by norm_num) (f := indicatorReward t)
      (V := fun s => if s = false ∧ σ false = false then 2 * indicatorReward t false
        else if s = false then 1 else 2 * indicatorReward t true) (fun s => by
          simp only [Fintype.sum_bool, hker]
          simp only [twoStates]
          cases s <;> cases hs : σ false <;> cases t <;> simp [indicatorReward] <;> norm_num)
    rw [← h]
    cases hs : σ false <;> simp
  refine PMF.ext fun t => ?_
  simp only [detVisitLaw, visitLaw, PMF.ofFintype_apply, chainOccupancy, Fintype.sum_bool,
    PMF.pure_apply, twoLaws]
  congr 1
  rw [hval]
  cases hs : σ false <;> cases t <;> simp [indicatorReward] <;> norm_num

/-- The weights $3/5$ on the policy that always keeps and $2/5$ on the policy that always leaves. -/
noncomputable def bestWeights : PMF (Bool → Bool) :=
  PMF.ofFintype (fun σ => ENNReal.ofReal ((if σ = fun _ => false then 3 / 5 else 0) +
    (if σ = fun _ => true then 2 / 5 else 0))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => add_nonneg (by split_ifs <;> norm_num)
        (by split_ifs <;> norm_num)]
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
      norm_num)

/-- The masses of these weights. -/
theorem bestWeights_toReal (σ : Bool → Bool) : (bestWeights σ).toReal =
    (if σ = fun _ => false then 3 / 5 else 0) + (if σ = fun _ => true then 2 / 5 else 0) := by
  rw [bestWeights, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

/-- The masses of a mixture. -/
theorem bind_toReal {X S : Type*} [Fintype X] (p : PMF X) (W : X → PMF S) (t : S) :
    ((p.bind W) t).toReal = ∑ x, (p x).toReal * (W x t).toReal := by
  simp only [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ ↦
    ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top t)), ENNReal.toReal_mul]

/-- The mixture of the visited states is $(4/5, 1/5)$. -/
theorem mixture_toReal (t : Bool) :
    ((bestWeights.bind (detVisitLaw twoStates (1 / 2) twoStates_stochastic (by norm_num)
      (by norm_num) (PMF.pure false))) t).toReal = if t = false then 4 / 5 else 1 / 5 := by
  rw [bind_toReal]
  simp only [detVisitLaw_twoStates, bestWeights_toReal, twoLaws_toReal, add_mul, ite_mul,
    zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  cases t <;> norm_num

/-- Both laws are at relative entropy $\log(5/4)$ from the mixture. -/
theorem divergence_toReal (a : Bool) :
    (klDiv (twoLaws a).toMeasure (bestWeights.bind (detVisitLaw twoStates (1 / 2)
      twoStates_stochastic (by norm_num) (by norm_num) (PMF.pure false))).toMeasure).toReal =
        Real.log (5 / 4) := by
  have hq : ∀ t, ((bestWeights.bind (detVisitLaw twoStates (1 / 2) twoStates_stochastic
      (by norm_num) (by norm_num) (PMF.pure false))) t) ≠ 0 := fun t h => by
    have := mixture_toReal t
    rw [h, ENNReal.toReal_zero] at this
    cases t <;> norm_num at this
  rw [toReal_klDiv_toMeasure fun t h => absurd h (hq t), Fintype.sum_bool]
  simp only [twoLaws_toReal, mixture_toReal]
  cases a
  · norm_num
  · have h : Real.log (5 / 4) = (Real.log (5 / 8) + Real.log (5 / 2)) / 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num),
        show (5 / 8 : ℝ) * (5 / 2) = (5 / 4) ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [h]
    norm_num
    ring

/-- These weights have the information $\log(5/4)$ and attain the capacity. -/
theorem bestWeights_capacity :
    information (detVisitLaw twoStates (1 / 2) twoStates_stochastic (by norm_num) (by norm_num)
        (PMF.pure false)) bestWeights = Real.log (5 / 4) ∧
      information (detVisitLaw twoStates (1 / 2) twoStates_stochastic (by norm_num) (by norm_num)
        (PMF.pure false)) bestWeights = capacity (detVisitLaw twoStates (1 / 2)
          twoStates_stochastic (by norm_num) (by norm_num) (PMF.pure false)) := by
  have hkl : ∀ σ, (klDiv (detVisitLaw twoStates (1 / 2) twoStates_stochastic (by norm_num)
      (by norm_num) (PMF.pure false) σ).toMeasure (bestWeights.bind (detVisitLaw twoStates
        (1 / 2) twoStates_stochastic (by norm_num) (by norm_num) (PMF.pure false))).toMeasure) =
          ENNReal.ofReal (Real.log (5 / 4)) := fun σ => by
    rw [detVisitLaw_twoStates, ← divergence_toReal (σ false), ENNReal.ofReal_toReal]
    rw [Ne, klDiv_toMeasure_eq_top_iff]
    rintro ⟨t, ht, -⟩
    have := mixture_toReal t
    rw [ht, ENNReal.toReal_zero] at this
    cases t <;> norm_num at this
  have hinfo : information (detVisitLaw twoStates (1 / 2) twoStates_stochastic (by norm_num)
      (by norm_num) (PMF.pure false)) bestWeights = Real.log (5 / 4) := by
    rw [(optimal_weights _ _).1]
    simp only [hkl, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4)),
      ← sum_mul, bestWeights_toReal, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    norm_num
  refine ⟨hinfo, (optimal_weights _ _).2.1.2 fun σ => ?_⟩
  rw [hkl, hinfo]

/-- Every stationary policy of this process visits states at relative entropy at most $\log(5/4)$
from the mixture, and the capacity is $\log(5/4)$. -/
example (π : Bool → Bool → ℝ) (hπ : IsRowStochastic π) :
    klDiv (visitLaw twoStates (1 / 2) twoStates_stochastic (by norm_num) (by norm_num)
        (PMF.pure false) π hπ).toMeasure (bestWeights.bind (detVisitLaw twoStates (1 / 2)
          twoStates_stochastic (by norm_num) (by norm_num) (PMF.pure false))).toMeasure ≤
      ENNReal.ofReal (Real.log (5 / 4)) ∧
    capacity (detVisitLaw twoStates (1 / 2) twoStates_stochastic (by norm_num) (by norm_num)
      (PMF.pure false)) = Real.log (5 / 4) := by
  obtain ⟨h1, h2⟩ := bestWeights_capacity
  have h := (best_skills twoStates_stochastic (by norm_num) (by norm_num) (PMF.pure false)).2.2.1
    bestWeights h2
  refine ⟨?_, h2 ▸ h1⟩
  have := h.1 π hπ
  rwa [← h2, h1] at this

/-- In the process with two states, the capacity is at most $\log 2$, and the policies of positive
weight are at relative entropy exactly the capacity from the mixture. -/
example : capacity (detVisitLaw twoStates (1 / 2) twoStates_stochastic (by norm_num) (by norm_num)
      (PMF.pure false)) ≤ Real.log 2 ∧
    ∀ σ, bestWeights σ ≠ 0 → (klDiv (detVisitLaw twoStates (1 / 2) twoStates_stochastic
      (by norm_num) (by norm_num) (PMF.pure false) σ).toMeasure (bestWeights.bind
        (detVisitLaw twoStates (1 / 2) twoStates_stochastic (by norm_num) (by norm_num)
          (PMF.pure false))).toMeasure).toReal = capacity (detVisitLaw twoStates (1 / 2)
            twoStates_stochastic (by norm_num) (by norm_num) (PMF.pure false)) := by
  have h := best_skills twoStates_stochastic (γ := 1 / 2) (by norm_num) (by norm_num)
    (PMF.pure false)
  exact ⟨by simpa using h.2.2.2, (h.2.2.1 bestWeights bestWeights_capacity.2).2⟩

/-- Any weights on finitely many stationary policies of this process can be replaced by weights on
at most two deterministic stationary policies with at least the same information. -/
example {ι : Type*} [Fintype ι] (π : ι → Bool → Bool → ℝ) (hπ : ∀ k, IsRowStochastic (π k))
    (p : PMF ι) : ∃ p' : PMF (Bool → Bool), #{σ | p' σ ≠ 0} ≤ 2 ∧
      information (fun k => visitLaw twoStates (1 / 2) twoStates_stochastic (by norm_num)
        (by norm_num) (PMF.pure false) (π k) (hπ k)) p ≤
      information (detVisitLaw twoStates (1 / 2) twoStates_stochastic (by norm_num)
        (by norm_num) (PMF.pure false)) p' := by
  obtain ⟨p', h1, -, h3⟩ := deterministic_skills (γ := 1 / 2) twoStates_stochastic
    (by norm_num) (by norm_num) (PMF.pure false) π hπ p
  exact ⟨p', by simpa using h1, h3⟩

/-- In the process with two states, any weights on finitely many stationary policies have
information at most $\log(5/4)$. -/
example (m : ℕ) (π : Fin m → Bool → Bool → ℝ) (hπ : ∀ k, IsRowStochastic (π k))
    (u : PMF (Fin m)) :
    information (fun k => visitLaw twoStates (1 / 2) twoStates_stochastic (by norm_num)
      (by norm_num) (PMF.pure false) (π k) (hπ k)) u ≤ Real.log (5 / 4) := by
  have h := (best_skills twoStates_stochastic (γ := 1 / 2) (by norm_num) (by norm_num)
    (PMF.pure false)).1 m π hπ u
  rwa [← bestWeights_capacity.2, bestWeights_capacity.1] at h

/-- The star process with three states and $\gamma = 9/10$: some weights of largest information are
positive on exactly three deterministic stationary policies. -/
example : ∃ hγ0 : (0 : ℝ) ≤ 9 / 10,
    ∃ p : PMF (Fin 3 → Fin 3), #{σ | p σ ≠ 0} = 3 ∧
      information (detVisitLaw (starProcess 3 0) (9 / 10) (starProcess_stochastic 3 0) hγ0
        (by norm_num) (PMF.pure 0)) p = capacity (detVisitLaw (starProcess 3 0) (9 / 10)
          (starProcess_stochastic 3 0) hγ0 (by norm_num) (PMF.pure 0)) := by
  obtain ⟨hγ0, -, h⟩ := exists_needing_card_skills (n := 3) (by norm_num) (γ := 9 / 10)
    (by norm_num) (by norm_num)
  exact ⟨hγ0, h⟩

/-- In the same process, all weights on deterministic stationary policies that attain the largest
information are positive on at least three of them. -/
example (p : PMF (Fin 3 → Fin 3))
    (hp : information (detVisitLaw (starProcess 3 0) (9 / 10) (starProcess_stochastic 3 0)
      (by norm_num) (by norm_num) (PMF.pure 0)) p = capacity (detVisitLaw (starProcess 3 0)
        (9 / 10) (starProcess_stochastic 3 0) (by norm_num) (by norm_num) (PMF.pure 0))) :
    3 ≤ #{σ | p σ ≠ 0} := by
  obtain ⟨hγ0, h, -⟩ := exists_needing_card_skills (n := 3) (by norm_num) (γ := 9 / 10)
    (by norm_num) (by norm_num)
  exact h p hp

/-- With $\gamma = 0$ every law of visited states is the start law, so all weights on deterministic
stationary policies have information $0$. -/
example {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] (M : MDP S A ℝ)
    (hM : M.Stochastic) (μ : PMF S) (p : PMF (S → A)) :
    information (detVisitLaw M 0 hM le_rfl zero_lt_one μ) p = 0 := by
  have h : detVisitLaw M 0 hM le_rfl zero_lt_one μ = fun _ => μ := by
    funext σ
    refine PMF.ext fun t => ?_
    have hv : ∀ s, chainValue (stateKernel M (detPolicy σ))
        (isRowStochastic_stateKernel hM (isRowStochastic_detPolicy σ)) 0 le_rfl zero_lt_one
          (indicatorReward t) s = indicatorReward t s := fun s => by
      rw [chainValue_eq]
      simp
    simp only [detVisitLaw, visitLaw, PMF.ofFintype_apply, chainOccupancy, hv, indicatorReward,
      sub_zero, one_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    exact ENNReal.ofReal_toReal (μ.apply_ne_top t)
  rw [h]
  exact information_const μ p

/-- With one state, or with one action, the capacity of the laws of visited states is $0$. -/
example {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (μ : PMF S) (h : Fintype.card S = 1 ∨ Fintype.card A = 1) :
    capacity (detVisitLaw M γ hM hγ0 hγ1 μ) = 0 := by
  refine le_antisymm ?_ (Real.iSup_nonneg fun u => mutualInfo_nonneg _)
  rcases h with hS | hA
  · have := (best_skills hM hγ0 hγ1 μ).2.2.2
    rwa [hS, Nat.cast_one, Real.log_one] at this
  · obtain ⟨a₀, ha₀⟩ := Fintype.card_eq_one_iff.1 hA
    have hc : detVisitLaw M γ hM hγ0 hγ1 μ = fun _ => detVisitLaw M γ hM hγ0 hγ1 μ fun _ => a₀ := by
      funext σ
      congr 1
      funext s
      exact ha₀ (σ s)
    refine Real.iSup_nonpos fun u => ?_
    rw [hc, information_const]

end CSLibExtTest.Algorithms.Lean.MDP.DistinguishableSkills
