/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteMarkovChain
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Sum

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.PreorderRestrict
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Process.Filtration

/-!
# Fixation chain of a duplicate gene pair in the DDC model

This module builds the discrete fixation-event chain of the
duplication–degeneration–complementation (DDC) model: the carrier-set states,
the permitted subfunction-loss and coding-null mutations with their rates, the
normalized transition probabilities, and the existence of a finite-state Markov
chain realizing them.

Sources: A. Force et al., "Preservation of duplicate genes by complementary,
degenerative mutations", Genetics 151 (1999), 1531–1545, pp. 1533–1535,
equation 1 and Figure 2, https://doi.org/10.1093/genetics/151.4.1531;
M. Lynch and A. Force, "The probability of duplicate gene preservation by
subfunctionalization", Genetics 154 (2000), 459–473, pp. 461–466, Figures 1, 3
and 6, https://doi.org/10.1093/genetics/154.1.459.
-/

@[expose] public section

namespace WantedExt.Biology.DDCFixationChainWanted

open MeasureTheory
open scoped BigOperators

/-- The two gene copies, labelled `0` and `1`. -/
abbrev Copy := Fin 2

/-- Each subfunction has a nonempty set of retaining copies. -/
abbrev State (z : ℕ) := Fin z → {s : Finset Copy // s.Nonempty}

def initialState (z : ℕ) : State z :=
  fun _ => ⟨Finset.univ, Finset.univ_nonempty⟩

def SoleCarrier {z : ℕ} (s : State z) (c : Copy) (j : Fin z) : Prop :=
  (s j).val = {c}

def Nonfunctionalized {z : ℕ} (s : State z) : Prop :=
  ∃ c : Copy, ∀ j : Fin z, c ∉ (s j).val

def Subfunctionalized {z : ℕ} (s : State z) : Prop :=
  ∀ c : Copy, ∃ j : Fin z, SoleCarrier s c j

def Resolved {z : ℕ} (s : State z) : Prop :=
  Nonfunctionalized s ∨ Subfunctionalized s

/-- Left: loss of one subfunction by one copy. Right: a coding-null mutation. -/
abbrev Mutation (z : ℕ) := (Fin z × Copy) ⊕ Copy

def Permitted {z : ℕ} (s : State z) (e : Mutation z) : Prop :=
  ¬Resolved s ∧ match e with
    | .inl (j, c) => c ∈ (s j).val ∧ ¬SoleCarrier s c j
    | .inr c => ∀ j : Fin z, ¬SoleCarrier s c j

/-- The carrier sets after mutation `e` in state `s`: the loss of subfunction `j` by copy `c`
removes `c` from the carrier set of `j` and leaves the other sets unchanged; a coding-null
mutation of copy `c` removes `c` from every carrier set. -/
def mutationResult {z : ℕ} (s : State z) (e : Mutation z) : Fin z → Finset Copy :=
  match e with
  | .inl (j, c) => fun k => if k = j then (s k).val.erase c else (s k).val
  | .inr c => fun k => (s k).val.erase c

def mutationRate {z : ℕ} (μ_r μ_c : ℝ) (e : Mutation z) : ℝ :=
  match e with
  | .inl _ => μ_r
  | .inr _ => μ_c

noncomputable def totalRate {z : ℕ} (μ_r μ_c : ℝ) (s : State z) : ℝ := by
  classical
  exact ∑ e : Mutation z, if Permitted s e then mutationRate μ_r μ_c e else 0

/-- The sum, over the mutation events permitted in state `s` whose result is the state `t`, of
their rates: `μ_r` for each subfunction loss and `μ_c` for each coding-null mutation. Distinct
events with the same destination are counted separately. -/
noncomputable def destinationRate {z : ℕ} (μ_r μ_c : ℝ) (s t : State z) : ℝ := by
  classical
  exact ∑ e : Mutation z,
    if Permitted s e ∧ (∀ j, mutationResult s e j = (t j).val)
    then mutationRate μ_r μ_c e else 0

noncomputable def transitionProbability {z : ℕ} (μ_r μ_c : ℝ)
    (s t : State z) : ℝ := by
  classical
  exact if Resolved s then (if s = t then 1 else 0)
    else destinationRate μ_r μ_c s t / totalRate μ_r μ_c s

private theorem mutationResult_nonempty_aux (z : ℕ) (s : State z) (e : Mutation z)
    (h : Permitted s e) (j : Fin z) : (mutationResult s e j).Nonempty := by
  simp only [Permitted] at h
  obtain ⟨hres, hperm⟩ := h
  cases e with
  | inl ec =>
    obtain ⟨j₀, c₀⟩ := ec
    dsimp only at hperm
    obtain ⟨hmem, hnsole⟩ := hperm
    simp only [mutationResult]
    by_cases hj : j = j₀
    · subst hj
      rw [ite_eq_left rfl]
      simp only [SoleCarrier] at hnsole
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      cases (Finset.erase_eq_empty_iff _ _).mp hempty with
      | inl h => exact (s j).property.ne_empty h
      | inr h => exact hnsole h
    · rw [ite_eq_right hj]
      exact (s j).property
  | inr c₀ =>
    dsimp only at hperm
    simp only [mutationResult]
    have hnsole : (s j).val ≠ {c₀} := by
      simpa [SoleCarrier] using hperm j
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    cases (Finset.erase_eq_empty_iff _ _).mp hempty with
    | inl h => exact (s j).property.ne_empty h
    | inr h => exact hnsole h

private theorem totalRate_pos_aux (z : ℕ) (μ_r μ_c : ℝ) (hμ_r : 0 < μ_r)
    (hμ_c : 0 < μ_c) (s : State z) (h : ¬Resolved s) :
    0 < totalRate μ_r μ_c s := by
  classical
  have hsub : ¬Subfunctionalized s := fun hsub => h (Or.inr hsub)
  obtain ⟨c₀, hc₀⟩ := not_forall.mp hsub
  have hc₀' : ∀ j : Fin z, ¬SoleCarrier s c₀ j := not_exists.mp hc₀
  have hperm : Permitted s (.inr c₀) := ⟨h, hc₀'⟩
  have hnonneg : ∀ e : Mutation z,
      0 ≤ (if Permitted s e then mutationRate μ_r μ_c e else 0) := by
    intro e
    by_cases he : Permitted s e
    · rw [ite_eq_left he]
      cases e with
      | inl ec => simp only [mutationRate]; exact hμ_r.le
      | inr c => simp only [mutationRate]; exact hμ_c.le
    · rw [ite_eq_right he]
  have hpos : 0 < (if Permitted s (.inr c₀ : Mutation z)
      then mutationRate μ_r μ_c (.inr c₀ : Mutation z) else 0) := by
    rw [ite_eq_left hperm]
    simp only [mutationRate]
    exact hμ_c
  have hsum := Finset.sum_pos' (s := (Finset.univ : Finset (Mutation z)))
    (fun e _ => hnonneg e) ⟨.inr c₀, Finset.mem_univ _, hpos⟩
  simpa [totalRate] using hsum

private theorem destinationRate_nonneg_aux (z : ℕ) (μ_r μ_c : ℝ) (hμ_r : 0 < μ_r)
    (hμ_c : 0 < μ_c) (s t : State z) : 0 ≤ destinationRate μ_r μ_c s t := by
  classical
  simp only [destinationRate]
  apply Finset.sum_nonneg
  intro e _
  by_cases he : Permitted s e ∧ (∀ j, mutationResult s e j = (t j).val)
  · rw [ite_eq_left he]
    cases e with
    | inl ec => simp only [mutationRate]; exact hμ_r.le
    | inr c => simp only [mutationRate]; exact hμ_c.le
  · rw [ite_eq_right he]

private theorem totalRate_nonneg_aux (z : ℕ) (μ_r μ_c : ℝ) (hμ_r : 0 < μ_r)
    (hμ_c : 0 < μ_c) (s : State z) : 0 ≤ totalRate μ_r μ_c s := by
  classical
  simp only [totalRate]
  apply Finset.sum_nonneg
  intro e _
  by_cases he : Permitted s e
  · rw [ite_eq_left he]
    cases e with
    | inl ec => simp only [mutationRate]; exact hμ_r.le
    | inr c => simp only [mutationRate]; exact hμ_c.le
  · rw [ite_eq_right he]

private theorem transitionProbability_nonneg_aux (z : ℕ) (μ_r μ_c : ℝ)
    (hμ_r : 0 < μ_r) (hμ_c : 0 < μ_c) (s t : State z) :
    0 ≤ transitionProbability μ_r μ_c s t := by
  classical
  simp only [transitionProbability]
  by_cases hs : Resolved s
  · rw [ite_eq_left hs]
    by_cases hst : s = t
    · rw [ite_eq_left hst]; exact zero_le_one
    · rw [ite_eq_right hst]
  · rw [ite_eq_right hs]
    exact div_nonneg
      (destinationRate_nonneg_aux z μ_r μ_c hμ_r hμ_c s t)
      (totalRate_nonneg_aux z μ_r μ_c hμ_r hμ_c s)

private theorem sum_destinationRate_aux (z : ℕ) [Fintype (State z)]
    (μ_r μ_c : ℝ) (s : State z) :
    ∑ t : State z, destinationRate μ_r μ_c s t = totalRate μ_r μ_c s := by
  classical
  simp only [destinationRate, totalRate]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : Permitted s e
  · have hcond : ∀ t : State z, (Permitted s e ∧
        (∀ j, mutationResult s e j = (t j).val)) ↔
        (∀ j, mutationResult s e j = (t j).val) :=
      fun t => and_iff_right he
    simp only [hcond]
    rw [ite_eq_left he]
    let t₀ : State z := fun j => ⟨mutationResult s e j,
      mutationResult_nonempty_aux z s e he j⟩
    have hpt₀ : ∀ j, mutationResult s e j = (t₀ j).val := fun j => rfl
    have hiff : ∀ t : State z, (∀ j, mutationResult s e j = (t j).val) → t = t₀ := by
      intro t hpt
      funext j
      apply Subtype.ext
      change (t j).val = mutationResult s e j
      exact (hpt j).symm
    have h0 : ∀ t ∈ (Finset.univ : Finset (State z)), t ≠ t₀ →
        (if (∀ j, mutationResult s e j = (t j).val)
          then mutationRate μ_r μ_c e else 0) = 0 := by
      intro t _ ht
      exact ite_eq_right (fun hpt => ht (hiff t hpt))
    have h1 : (if (∀ j, mutationResult s e j = (t₀ j).val)
        then mutationRate μ_r μ_c e else 0) = mutationRate μ_r μ_c e :=
      ite_eq_left hpt₀
    have hsum := Finset.sum_eq_single (s := (Finset.univ : Finset (State z)))
      (f := fun t => if (∀ j, mutationResult s e j = (t j).val)
        then mutationRate μ_r μ_c e else 0) t₀ h0
      (fun hcon => absurd (Finset.mem_univ t₀) hcon)
    exact hsum.trans h1
  · have hzero : ∀ t : State z, (if Permitted s e ∧
        (∀ j, mutationResult s e j = (t j).val)
        then mutationRate μ_r μ_c e else 0) = 0 := by
      intro t
      exact ite_eq_right (fun hcon => he hcon.1)
    simp only [hzero, Finset.sum_const_zero]
    rw [ite_eq_right he]

open ProbabilityTheory in
private noncomputable def stepKernel {M : ℕ} (P : StochasticMatrix M) (n : ℕ) :
    Kernel ((i : ↥(Finset.Iic n)) → Fin (M + 1)) (Fin (M + 1)) :=
  (MathlibExt.Probability.FiniteMarkovChain.finiteChainKernel P).comap
    (fun x => x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

open ProbabilityTheory in
private theorem stepKernel_isMarkov {M : ℕ} (P : StochasticMatrix M) (n : ℕ) :
    IsMarkovKernel (stepKernel P n) := by
  unfold stepKernel
  infer_instance

private theorem if_eq_indicator_singleton {M : ℕ} (j : Fin (M + 1)) :
    (fun s : Fin (M + 1) => if s = j then (1:ℝ) else 0)
      = ({j} : Set (Fin (M + 1))).indicator (fun _ => (1:ℝ)) := by
  funext s
  by_cases hs : s = j
  · subst hs
    rw [ite_eq_left rfl]
    exact (Set.indicator_of_mem (Set.mem_singleton_iff.mpr rfl) (fun _ => (1:ℝ))).symm
  · rw [ite_eq_right hs]
    exact (Set.indicator_of_notMem
      (fun h => hs (Set.mem_singleton_iff.mp h)) (fun _ => (1:ℝ))).symm

open ProbabilityTheory in
private theorem integral_if_finiteChainKernel {M : ℕ} (P : StochasticMatrix M)
    (x j : Fin (M + 1)) :
    ∫ s, (if s = j then (1:ℝ) else 0)
      ∂(MathlibExt.Probability.FiniteMarkovChain.finiteChainKernel P x)
      = P.prob x j := by
  rw [if_eq_indicator_singleton j,
    integral_indicator (measurableSet_singleton j)]
  rw [setIntegral_const, smul_eq_mul, mul_one]
  have happly := MathlibExt.Probability.FiniteMarkovChain.finiteChainKernel_apply
    P x ({j} : Finset (Fin (M + 1)))
  rw [Finset.sum_singleton] at happly
  rw [Finset.coe_singleton] at happly
  change ((MathlibExt.Probability.FiniteMarkovChain.finiteChainKernel P x) {j}).toReal
    = P.prob x j
  rw [happly, ENNReal.toReal_ofReal (P.nonneg x j)]

private theorem sum_transitionProbability_aux (z : ℕ) [Fintype (State z)]
    (μ_r μ_c : ℝ) (hμ_r : 0 < μ_r) (hμ_c : 0 < μ_c)
    (s : State z) : ∑ t : State z, transitionProbability μ_r μ_c s t = 1 := by
  classical
  by_cases hs : Resolved s
  · have h0 : ∀ t ∈ (Finset.univ : Finset (State z)), t ≠ s →
        transitionProbability μ_r μ_c s t = 0 := by
      intro t _ ht
      unfold transitionProbability
      rw [ite_eq_left hs, ite_eq_right (Ne.symm ht)]
    have h1 : transitionProbability μ_r μ_c s s = 1 := by
      unfold transitionProbability
      rw [ite_eq_left hs, ite_eq_left rfl]
    have hsum := Finset.sum_eq_single (s := (Finset.univ : Finset (State z)))
      (f := fun t => transitionProbability μ_r μ_c s t) s h0
      (fun hcon => absurd (Finset.mem_univ s) hcon)
    exact hsum.trans h1
  · have hpt : ∀ t : State z, transitionProbability μ_r μ_c s t =
        destinationRate μ_r μ_c s t / totalRate μ_r μ_c s := by
      intro t
      simp only [transitionProbability]
      rw [ite_eq_right hs]
    simp only [hpt]
    rw [← Finset.sum_div, sum_destinationRate_aux z μ_r μ_c s]
    exact div_self (ne_of_gt (totalRate_pos_aux z μ_r μ_c hμ_r hμ_c s hs))

open ProbabilityTheory in
private theorem markovChain_exists_aux (M : ℕ) (P : StochasticMatrix M)
    (start : Fin (M + 1)) :
    ∃ (μ : Measure (ℕ → Fin (M + 1)))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin (M + 1)))),
      IsProbabilityMeasure μ ∧
      MathlibExt.Probability.FiniteMarkovChain.IsFiniteMarkovChain
        (fun n ω => ω n) P ℱ μ ∧
      (∀ᵐ ω ∂μ, ω 0 = start) := by
  classical
  have hMarkov : ∀ n : ℕ, IsMarkovKernel (stepKernel P n) :=
    fun n => stepKernel_isMarkov P n
  let x₀ : (i : ↥(Finset.Iic 0)) → Fin (M + 1) := fun _ => start
  set μ : Measure (ℕ → Fin (M + 1)) :=
    Kernel.traj (X := fun _ => Fin (M + 1)) (stepKernel P) 0 x₀ with hμ
  set ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin (M + 1))) :=
    Filtration.piLE (X := fun _ => Fin (M + 1)) with hℱ
  have hProb : IsProbabilityMeasure μ := by
    rw [hμ]
    infer_instance
  refine ⟨μ, ℱ, hProb, ?_, ?_⟩
  · constructor
    · intro n
      rw [hℱ, Filtration.piLE_eq_comap_frestrictLe]
      have heq : (fun ω : ℕ → Fin (M + 1) => ω n)
          = (fun y : (i : ↥(Finset.Iic n)) → Fin (M + 1) =>
              y ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
            ∘ (Preorder.frestrictLe (π := fun _ => Fin (M + 1)) n) := rfl
      rw [heq]
      exact (measurable_pi_apply _).comp (comap_measurable _)
    · intro n j
      change μ[fun ω : ℕ → Fin (M + 1) => if ω (n + 1) = j then (1:ℝ) else 0 | ℱ n]
        =ᵐ[μ] fun ω : ℕ → Fin (M + 1) => P.prob (ω n) j
      have hf_measSet : MeasurableSet
          ((fun ω : ℕ → Fin (M + 1) => ω (n + 1)) ⁻¹' ({j} : Set (Fin (M + 1)))) :=
        (measurable_pi_apply (n + 1)) (measurableSet_singleton j)
      have hf_eq : (fun ω : ℕ → Fin (M + 1) => if ω (n + 1) = j then (1:ℝ) else 0)
          = ((fun ω : ℕ → Fin (M + 1) => ω (n + 1)) ⁻¹' ({j} : Set (Fin (M + 1)))).indicator
            (fun _ => (1:ℝ)) := by
        funext ω
        by_cases hs : ω (n + 1) = j
        · rw [ite_eq_left hs]
          have hmem : ω ∈ (fun ω : ℕ → Fin (M + 1) => ω (n + 1)) ⁻¹' ({j} : Set _) := by
            simpa using hs
          exact (Set.indicator_of_mem hmem (fun _ => (1:ℝ))).symm
        · rw [ite_eq_right hs]
          have hmem : ω ∉ (fun ω : ℕ → Fin (M + 1) => ω (n + 1)) ⁻¹' ({j} : Set _) := by
            simpa using hs
          exact (Set.indicator_of_notMem hmem (fun _ => (1:ℝ))).symm
      have hf_int : Integrable
          (fun ω : ℕ → Fin (M + 1) => if ω (n + 1) = j then (1:ℝ) else 0) μ := by
        rw [hf_eq]
        exact (integrable_const (1:ℝ)).indicator hf_measSet
      rw [hμ, hℱ]
      have hcond := Kernel.condExp_traj (X := fun _ => Fin (M + 1)) (κ := stepKernel P)
        (a := 0) (b := n) (x₀ := x₀) (Nat.zero_le n) hf_int
      apply hcond.trans
      apply Filter.Eventually.of_forall
      intro x
      dsimp only
      have hmeas_h : Measurable (fun y : ℕ → Fin (M + 1) => y (n + 1)) :=
        measurable_pi_apply (n + 1)
      have hg_meas : Measurable (fun s : Fin (M + 1) => if s = j then (1:ℝ) else 0) := by
        rw [if_eq_indicator_singleton j]
        exact Measurable.indicator measurable_const (measurableSet_singleton j)
      have hint : (∫ y : ℕ → Fin (M + 1), (if y (n + 1) = j then (1:ℝ) else 0)
          ∂(Kernel.traj (X := fun _ => Fin (M + 1)) (stepKernel P) n
            (Preorder.frestrictLe (π := fun _ => Fin (M + 1)) n x)))
          = ∫ s : Fin (M + 1), (if s = j then (1:ℝ) else 0)
            ∂((Kernel.traj (X := fun _ => Fin (M + 1)) (stepKernel P) n
              (Preorder.frestrictLe (π := fun _ => Fin (M + 1)) n x)).map (fun y => y (n + 1))) :=
        (integral_map hmeas_h.aemeasurable hg_meas.aestronglyMeasurable).symm
      rw [hint]
      have hmap_eq : ((Kernel.traj (X := fun _ => Fin (M + 1)) (stepKernel P) n
          (Preorder.frestrictLe (π := fun _ => Fin (M + 1)) n x)).map (fun y => y (n + 1)))
          = (stepKernel P n) (Preorder.frestrictLe (π := fun _ => Fin (M + 1)) n x) := by
        have h1 := DFunLike.congr_fun
          (Kernel.map_traj_succ_self (X := fun _ => Fin (M + 1)) (κ := stepKernel P) (a := n))
          (Preorder.frestrictLe (π := fun _ => Fin (M + 1)) n x)
        rw [Kernel.map_apply _ hmeas_h _] at h1
        exact h1
      rw [hmap_eq]
      have hlast : (Preorder.frestrictLe (π := fun _ => Fin (M + 1)) n x)
          ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = x n := rfl
      have hcomap : (stepKernel P n) (Preorder.frestrictLe (π := fun _ => Fin (M + 1)) n x)
          = MathlibExt.Probability.FiniteMarkovChain.finiteChainKernel P (x n) := by
        simp only [stepKernel, Kernel.comap_apply, hlast]
      rw [hcomap]
      exact integral_if_finiteChainKernel P (x n) j
  · rw [hμ]
    have hmap : (Kernel.traj (X := fun _ => Fin (M + 1)) (stepKernel P) 0 x₀).map
        (Preorder.frestrictLe (π := fun _ => Fin (M + 1)) 0) = Measure.dirac x₀ := by
      have h1 := Kernel.traj_map_frestrictLe_apply (X := fun _ => Fin (M + 1))
        (κ := stepKernel P) 0 0 x₀
      have h2 : Kernel.partialTraj (X := fun _ => Fin (M + 1)) (κ := stepKernel P) 0 0
          = Kernel.id :=
        Kernel.partialTraj_self (X := fun _ => Fin (M + 1)) (κ := stepKernel P) 0
      rw [h1, h2]
      exact Kernel.id_apply x₀
    have hdirac : ∀ᵐ y ∂(Measure.dirac x₀), y = x₀ :=
      (ae_dirac_iff (measurableSet_singleton x₀)).mpr rfl
    have hae_map : ∀ᵐ y ∂((Kernel.traj (X := fun _ => Fin (M + 1)) (stepKernel P) 0 x₀).map
        (Preorder.frestrictLe (π := fun _ => Fin (M + 1)) 0)), y = x₀ := by
      rw [hmap]
      exact hdirac
    have hae : ∀ᵐ ω ∂(Kernel.traj (X := fun _ => Fin (M + 1)) (stepKernel P) 0 x₀),
        Preorder.frestrictLe (π := fun _ => Fin (M + 1)) 0 ω = x₀ :=
      (ae_map_iff (Preorder.measurable_frestrictLe (X := fun _ => Fin (M + 1)) 0).aemeasurable
        (measurableSet_singleton x₀)).mp hae_map
    filter_upwards [hae] with ω hω
    exact congrFun hω ⟨0, Finset.mem_Iic.mpr le_rfl⟩

/-- The discrete fixation-event chain of the duplication–degeneration–complementation
(DDC) model exists for any number `z : ℕ` of independently mutable subfunctions and
positive subfunction-loss and coding-null rates. Its states are the tuples of nonempty
carrier sets, indexed bijectively by a finite interval. It starts with both copies
retaining every subfunction, permits precisely the two mutation classes in `Permitted`,
and on each unresolved state normalizes the sum of event rates into each destination by
the positive total rate (for `z = 0`, the unique empty tuple is already resolved and
absorbing). Both nonfunctionalization and subfunctionalization are absorbing. The coordinate process
on discrete path space realizes the chain, with its initial state fixed almost surely.
The labels `0` and `1` represent copies `1` and `2` in the sources.

Sources: A. Force et al., "Preservation of duplicate genes by complementary, degenerative
mutations", Genetics 151 (1999), 1531–1545, pp. 1533–1535, equation 1 and Figure 2,
https://doi.org/10.1093/genetics/151.4.1531; M. Lynch and A. Force, "The probability of
duplicate gene preservation by subfunctionalization", Genetics 154 (2000), 459–473,
pp. 461–466, Figures 1, 3 and 6, https://doi.org/10.1093/genetics/154.1.459. -/
public theorem fixationChain_exists (z : ℕ)
    (μ_r μ_c : ℝ) (hμ_r : 0 < μ_r) (hμ_c : 0 < μ_c) :
    ∃ (M : ℕ) (encode : State z ≃ Fin (M + 1)) (P : StochasticMatrix M)
      (μ : Measure (ℕ → Fin (M + 1)))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin (M + 1)))),
      IsProbabilityMeasure μ ∧
      MathlibExt.Probability.FiniteMarkovChain.IsFiniteMarkovChain
        (fun n ω => ω n) P ℱ μ ∧
      (∀ᵐ ω ∂μ, ω 0 = encode (initialState z)) ∧
      (∀ s : State z, ¬Resolved s → 0 < totalRate μ_r μ_c s) ∧
      (∀ (s : State z) (e : Mutation z), Permitted s e →
        ∀ j, (mutationResult s e j).Nonempty) ∧
      (∀ s t : State z, P.prob (encode s) (encode t) = transitionProbability μ_r μ_c s t)
    := by
  classical
  let : Fintype (State z) := by infer_instance
  have hpos : 0 < Fintype.card (State z) := Fintype.card_pos_iff.mpr ⟨initialState z⟩
  have h1le : 1 ≤ Fintype.card (State z) := hpos
  set M : ℕ := Fintype.card (State z) - 1 with hM
  have hcardEq : Fintype.card (State z) = M + 1 := by
    rw [hM]
    exact (Nat.sub_add_cancel h1le).symm
  let encode : State z ≃ Fin (M + 1) := Fintype.equivFinOfCardEq hcardEq
  let P : StochasticMatrix M :=
    { prob := fun i j => transitionProbability μ_r μ_c (encode.symm i) (encode.symm j)
      nonneg := fun i j => transitionProbability_nonneg_aux z μ_r μ_c hμ_r hμ_c _ _
      row_sum := fun i => by
        have hreindex := Equiv.sum_comp (encode.symm)
          (fun t : State z => transitionProbability μ_r μ_c (encode.symm i) t)
        simpa using hreindex.trans
          (sum_transitionProbability_aux z μ_r μ_c hμ_r hμ_c (encode.symm i)) }
  obtain ⟨μ, ℱ, hProb, hMarkov, hae⟩ := markovChain_exists_aux M P (encode (initialState z))
  refine ⟨M, encode, P, μ, ℱ, hProb, hMarkov, hae, ?_, ?_, ?_⟩
  · intro s hs
    exact totalRate_pos_aux z μ_r μ_c hμ_r hμ_c s hs
  · intro s e h j
    exact mutationResult_nonempty_aux z s e h j
  · intro s t
    change transitionProbability μ_r μ_c (encode.symm (encode s)) (encode.symm (encode t))
      = transitionProbability μ_r μ_c s t
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end WantedExt.Biology.DDCFixationChainWanted
