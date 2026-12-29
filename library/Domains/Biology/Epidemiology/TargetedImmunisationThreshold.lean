/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Order.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.InfinitePi

/-!
# Targeted immunisation thresholds for the contact process on power-law trees

The contact process with infection rate `lam` and recovery rate one, started from the infected
root, on a supercritical Galton–Watson tree whose offspring law has the tail
`P(X ≥ k) ~ cstar * k ^ (2 - τ)`. Vertices with more than `T` children are removed with their
descendants (immunisation) or keep no children (truncation).

## Main definitions

All names are in the namespace
`WantedExt.Biology.Epidemiology.TargetedImmunisationThresholdWanted`.

* `EdgeIdx`, `arrTime`, `recTime`: the arrows and the times of the infection and recovery marks.
* `inTree`: the truncated or immunised tree.
* `InfectHop`, `IsInfectStep`, `IsInfectChain`, `everInfected`: infection paths in the graphical
  construction and the vertices they reach.
* `survProb`: the probability that infinitely many vertices are ever infected.
* `rhoCrit`: the critical constant for `τ < 2.5`.

## Main results

`WantedExt.Biology.Epidemiology.TargetedImmunisationThresholdWanted.targetedImmunisation_threshold`
gives the threshold for `T` and the order of the survival probability above it, for `τ < 2.5`,
`τ = 2.5`, `2.5 < τ ≤ 3` and `3 < τ`, with constants that do not depend on `T` or on the choice
between immunisation and truncation.

## Proof

The infection cannot reach depth `n` faster than a process driven by the finitely many clocks of
the tree up to that depth. Independent exponential clocks regenerate when one of them rings, so
the probability to reach depth `n` is at most any nonnegative function that is superharmonic for
this process and at least `1` on the target (`hitP_le`), and `1` minus a nonnegative superharmonic
function that is at least `1` at extinction bounds it from below (`le_hitP`).

* Upper bounds: without stars (vertices with many children) the potential is a sum over the
  infected vertices. With stars it contains a bounded concave function of the number of infected
  stars and of the infection close to them, either for each star separately or for all stars of a
  tree with few stars.
* Lower bounds: for `τ ≤ 2.5` a product over the infected vertices, which only uses infections
  from parents to children. For `2.5 < τ` a functional which follows an infected star and the
  paths of boundedly many children from it to the next stars.
* The bounds are integrated over the tree with the recursive structure of the Galton–Watson law,
  and the powers of `lam` come from the truncated moments and the tail of the offspring law.

Source: J. Fernley and E. Jacob, "Targeted immunization thresholds for the contact process on
power-law trees", Stochastic Processes and their Applications 176 (2024), 104425; numbering as in
arXiv:2312.04438: Section 1, main theorem and the claim on immunisation versus truncation;
Proposition 4.1 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.TargetedImmunisationThresholdWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology

/-- Index of a potential directed infection arrow: the parent vertex `u`, the child slot `i`
(the arrow runs between `u` and `u ++ [i]`), and the direction (`true` = parent to child,
`false` = child to parent). -/
abbrev EdgeIdx := List ℕ × ℕ × Bool

/-- Cumulative time of the `j`-th potential infection arrow along the edge `e`, from the
inter-arrival times `arrT`. At infection rate `lam` the arrow occurs at
`arrTime arrT e j ω / lam`. -/
def arrTime {Ω : Type*} (arrT : EdgeIdx → ℕ → Ω → ℝ)
    (e : EdgeIdx) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range (j + 1), arrT e n ω

/-- Cumulative time of the `j`-th recovery mark at the vertex `v`, from the inter-arrival
times `recT`. -/
def recTime {Ω : Type*} (recT : List ℕ → ℕ → Ω → ℝ)
    (v : List ℕ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range (j + 1), recT v n ω

/-- The truncated (`imm = false`) or immunised (`imm = true`) Galton–Watson tree with
offspring counts `ξ` and threshold `T`: `v` is a vertex when every strict ancestor has at
most `T` offspring and each child index is in range; under immunisation `v` itself must
also have at most `T` offspring (vertices with more are removed with their descendants),
while under truncation such vertices stay but have no children. The root `[]` is always a
vertex under truncation. -/
def inTree {Ω : Type*} (ξ : List ℕ → Ω → ℕ) (T : ℕ) (imm : Bool)
    (v : List ℕ) (ω : Ω) : Prop :=
  (∀ (u : List ℕ) (i : ℕ) (w : List ℕ), v = u ++ [i] ++ w → i < ξ u ω ∧ ξ u ω ≤ T) ∧
    (imm = true → ξ v ω ≤ T)

/-- One hop of an infection path: consecutive vertices together with the directed edge
index and the arrow event carrying the infection. -/
structure InfectHop where
  src : List ℕ
  dst : List ℕ
  edge : EdgeIdx
  ev : ℕ

/-- One step of an infection path: from `a` to the adjacent tree vertex `b` via the `j`-th
potential arrow along `e`, occurring at time `arrTime arrT e j ω / lam` after the previous
time `tPrev` (with `0 ≤ tPrev`), while `a` has no recovery mark in between. -/
def IsInfectStep {Ω : Type*} (arrT : EdgeIdx → ℕ → Ω → ℝ)
    (recT : List ℕ → ℕ → Ω → ℝ) (tree : List ℕ → Ω → Prop)
    (lam tPrev : ℝ) (a b : List ℕ) (e : EdgeIdx) (j : ℕ) (ω : Ω) : Prop :=
  tree a ω ∧ tree b ω ∧ 0 ≤ tPrev ∧
    (∃ i : ℕ, (e = (a, i, true) ∧ b = a ++ [i]) ∨
      (e = (b, i, false) ∧ a = b ++ [i])) ∧
    tPrev ≤ arrTime arrT e j ω / lam ∧
    ∀ m : ℕ, recTime recT a m ω ∉ Set.Ioo tPrev (arrTime arrT e j ω / lam)

/-- A chain of hops is a valid infection path from time `tPrev` onwards: every hop is a
valid step at the running time, consecutive hops chain, and time advances along arrows. -/
def IsInfectChain {Ω : Type*} (arrT : EdgeIdx → ℕ → Ω → ℝ)
    (recT : List ℕ → ℕ → Ω → ℝ) (tree : List ℕ → Ω → Prop)
    (lam : ℝ) (ω : Ω) (hops : List InfectHop) (tPrev : ℝ) : Prop :=
  match hops with
  | [] => True
  | h :: t =>
      IsInfectStep arrT recT tree lam tPrev h.src h.dst h.edge h.ev ω ∧
        (match t with
          | [] => True
          | h2 :: _ => h2.src = h.dst) ∧
        IsInfectChain arrT recT tree lam ω t (arrTime arrT h.edge h.ev ω / lam)

/-- `v` is ever infected (starting from only the root infected at time `0`): there is a
nonempty chain of hops from the root to `v` forming a valid infection path. -/
def everInfected {Ω : Type*} (arrT : EdgeIdx → ℕ → Ω → ℝ)
    (recT : List ℕ → ℕ → Ω → ℝ) (tree : List ℕ → Ω → Prop)
    (lam : ℝ) (v : List ℕ) (ω : Ω) : Prop :=
  ∃ (hops : List InfectHop) (hne : hops ≠ []),
    (hops.head hne).src = [] ∧
      (hops.getLast hne).dst = v ∧ IsInfectChain arrT recT tree lam ω hops 0

/-- The (annealed) survival probability `P^T_surv(λ)` of the contact process with infection
rate `lam`, started from only the root infected, on the truncated (`imm = false`) or
immunised (`imm = true`) Galton–Watson tree with offspring counts `ξ`, threshold `T`,
arrow clocks `arrT` and recovery clocks `recT`: the `P`-probability that infinitely many
vertices are ever infected. `P.real` takes values in `[0, 1]` for a probability
measure. -/
noncomputable def survProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : List ℕ → Ω → ℕ) (arrT : EdgeIdx → ℕ → Ω → ℝ)
    (recT : List ℕ → ℕ → Ω → ℝ) (T : ℕ) (imm : Bool) (lam : ℝ) : ℝ :=
  P.real {ω | {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite}

/-- The critical constant `ρ_c = ((3-τ)/((τ-2)c⋆))^{1/(3-τ)}` of the `τ < 2.5` regime
(Fernley and Jacob 2024, Proposition 4.1, Eq. (def_rho_c)). -/
noncomputable def rhoCrit (τ cstar : ℝ) : ℝ :=
  ((3 - τ) / ((τ - 2) * cstar)) ^ (1 / (3 - τ))

end WantedExt.Biology.Epidemiology.TargetedImmunisationThresholdWanted

end

namespace WantedExt.Biology.Epidemiology.TargetedImmunisationThresholdWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

/-! ### Product measures and the exponential law -/

/-- The infinite product over `ι` splits off the coordinate matched with `none`. -/
private lemma infinitePi_option {ι κ α : Type*} [MeasurableSpace α] (E : ι ≃ Option κ)
    (μ : Measure α) [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi fun _ : κ => μ)).map
      (fun p i => (E i).elim p.1 p.2) = Measure.infinitePi fun _ : ι => μ := by
  classical
  have hm : Measurable fun (p : α × (κ → α)) (i : ι) => (E i).elim p.1 p.2 := by
    refine Measurable.of_eval fun i => ?_
    cases E i with
    | none => exact measurable_fst
    | some k => exact (measurable_pi_apply k).comp measurable_snd
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  set S : Finset (Option κ) := s.map E.toEmbedding with hS
  have hpre : (fun (p : α × (κ → α)) (i : ι) => (E i).elim p.1 p.2) ⁻¹' Set.pi (s : Set ι) t =
      (if none ∈ S then t (E.symm none) else Set.univ) ×ˢ
        Set.pi (Finset.eraseNone S : Set κ) (fun k => t (E.symm (some k))) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_eraseNone]
    have hmem : ∀ o, o ∈ S ↔ E.symm o ∈ s := by
      intro o
      simp only [hS, Finset.mem_map_equiv]
    constructor
    · intro h
      refine ⟨?_, fun k hk => ?_⟩
      · split_ifs with h0
        · simpa using h _ ((hmem _).1 h0)
        · trivial
      · simpa using h _ ((hmem _).1 hk)
    · rintro ⟨h1, h2⟩ i hi
      rcases ho : E i with _ | k
      · have h0 : none ∈ S := (hmem _).2 (by rw [← ho]; simpa using hi)
        rw [ite_eq_left h0, ← ho] at h1
        simpa using h1
      · have := h2 k ((hmem _).2 (by rw [← ho]; simpa using hi))
        rw [← ho] at this
        simpa using this
  have hms : MeasurableSet (Set.pi (s : Set ι) t) := MeasurableSet.pi s.countable_toSet
    fun i hi => ht i
  rw [Measure.map_apply hm hms, hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun k _ => ht _)]
  have h1 : ∏ i ∈ s, μ (t i) = ∏ o ∈ S, μ (t (E.symm o)) := by
    rw [hS, Finset.prod_map]; simp
  have h2 : ∏ k ∈ Finset.eraseNone S, μ (t (E.symm (some k))) =
      ∏ o ∈ S.erase none, μ (t (E.symm o)) := by
    rw [← Finset.map_some_eraseNone, Finset.prod_map]; rfl
  rw [h1, h2]
  split_ifs with h0
  · exact Finset.mul_prod_erase S (fun o => μ (t (E.symm o))) h0
  · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

private lemma lintegral_infinitePi_option {ι κ α : Type*} [MeasurableSpace α] (E : ι ≃ Option κ)
    (μ : Measure α) [IsProbabilityMeasure μ] {G : α × (κ → α) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ f, G (f (E.symm none), fun k => f (E.symm (some k)))
        ∂(Measure.infinitePi fun _ : ι => μ) =
      ∫⁻ a, ∫⁻ g, G (a, g) ∂(Measure.infinitePi fun _ : κ => μ) ∂μ := by
  have hm : Measurable fun (p : α × (κ → α)) (i : ι) => (E i).elim p.1 p.2 := by
    refine Measurable.of_eval fun i => ?_
    cases E i with
    | none => exact measurable_fst
    | some k => exact (measurable_pi_apply k).comp measurable_snd
  have hG' : Measurable fun f : ι → α => G (f (E.symm none), fun k => f (E.symm (some k))) :=
    hG.comp ((measurable_pi_apply _).prodMk (Measurable.of_eval fun k => measurable_pi_apply _))
  rw [← infinitePi_option E μ, lintegral_map hG' hm, ← lintegral_prod _ hG.aemeasurable]
  simp

/-- The tail of a sequence. -/
private def seqTail {α : Type*} (f : ℕ → α) : ℕ → α := fun n => f (n + 1)

private lemma measurable_seqTail {α : Type*} [MeasurableSpace α] :
    Measurable (seqTail (α := α)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- The natural numbers, as zero and the successors. -/
private def natOption : ℕ ≃ Option ℕ where
  toFun n := Nat.casesOn n none some
  invFun o := o.elim 0 Nat.succ
  left_inv n := by cases n <;> rfl
  right_inv o := by cases o <;> rfl

private lemma lintegral_infinitePi_head_tail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {G : α × (ℕ → α) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ f, G (f 0, seqTail f) ∂(Measure.infinitePi fun _ : ℕ => μ) =
      ∫⁻ a, ∫⁻ f, G (a, f) ∂(Measure.infinitePi fun _ : ℕ => μ) ∂μ :=
  lintegral_infinitePi_option natOption μ hG

private lemma lintegral_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (x : ι) {G : (∀ i, α i) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, G ξ ∂(Measure.pi μ) =
      ∫⁻ z, ∫⁻ ξ, G (Function.update ξ x z) ∂(Measure.pi μ) ∂(μ x) := by
  have hm : Measurable fun p : α x × (∀ i, α i) => Function.update p.2 x p.1 := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = x
    · subst h; simpa using measurable_fst
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_snd
  have key : ((μ x).prod (Measure.pi μ)).map
      (fun p : α x × (∀ i, α i) => Function.update p.2 x p.1) = Measure.pi μ := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    have hpre : (fun p : α x × (∀ i, α i) => Function.update p.2 x p.1) ⁻¹' Set.pi Set.univ s =
        s x ×ˢ Set.pi Set.univ (Function.update s x Set.univ) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      constructor
      · intro h
        refine ⟨by simpa using h x, fun i => ?_⟩
        by_cases hi : i = x
        · subst hi; simp
        · simpa [Function.update_of_ne hi] using h i
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i = x
        · subst hi; simpa using h1
        · simpa [Function.update_of_ne hi] using h2 i
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun i => μ i (s i)) (Finset.mem_univ x),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    simp only [Function.update_self, measure_univ, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  conv_lhs => rw [← key]
  rw [lintegral_map hG hm]
  exact lintegral_prod _ (hG.comp hm).aemeasurable

/-- The density of the rate-one exponential law. -/
private noncomputable def expDens (x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x then ENNReal.ofReal (Real.exp (-x)) else 0

private lemma measurable_expDens : Measurable expDens :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private instance instProbExp : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

private lemma expMeasure_one_eq : expMeasure 1 = volume.withDensity expDens := by
  have : expDens = exponentialPDF 1 := by
    funext x
    rw [exponentialPDF_eq]
    by_cases h : 0 ≤ x <;> simp [expDens, h]
  rw [this]; rfl

private lemma lintegral_expMeasure_one {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(expMeasure 1) = ∫⁻ x, expDens x * f x := by
  rw [expMeasure_one_eq, lintegral_withDensity_eq_lintegral_mul _ measurable_expDens hf]
  rfl

private lemma ae_pos_expMeasure : ∀ᵐ s ∂(expMeasure 1), 0 < s := by
  rw [expMeasure_one_eq, ae_withDensity_iff measurable_expDens]
  have hae0 : ∀ᵐ a ∂(volume : Measure ℝ), a ≠ 0 := by rw [ae_iff]; simp
  refine hae0.mono fun x hx h => ?_
  by_contra h'
  exact h (by simp [expDens, not_le.2 (lt_of_le_of_ne (not_lt.1 h') hx)])

/-! ### Regeneration of independent exponential clocks -/

/-- The law of one clock: independent rate-one exponential inter-arrival times. -/
private noncomputable def ringLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => expMeasure 1

private instance instProbRingLaw : IsProbabilityMeasure ringLaw := by
  unfold ringLaw; infer_instance

/-- Lower the first inter-arrival time of a clock by `s`. -/
private noncomputable def lowerHead (s : ℝ) (y : ℕ → ℝ) : ℕ → ℝ :=
  fun n => if n = 0 then y 0 - s else y n

private lemma measurable_lowerHead : Measurable fun p : ℝ × (ℕ → ℝ) => lowerHead p.1 p.2 := by
  refine Measurable.of_eval fun n => ?_
  by_cases h : n = 0
  · simp only [lowerHead, h]; fun_prop
  · simp only [lowerHead, h]; fun_prop

/-- Prepend a first inter-arrival time. -/
private def consHead (a : ℝ) (f : ℕ → ℝ) : ℕ → ℝ := fun n => if n = 0 then a else f (n - 1)

private lemma measurable_consHead : Measurable fun p : ℝ × (ℕ → ℝ) => consHead p.1 p.2 := by
  refine Measurable.of_eval fun n => ?_
  by_cases h : n = 0
  · simp only [consHead, h]; fun_prop
  · simp only [consHead, h]; fun_prop

private lemma consHead_head_tail (y : ℕ → ℝ) : consHead (y 0) (seqTail y) = y := by
  funext n
  cases n <;> simp [consHead, seqTail]

private lemma lowerHead_consHead (s a : ℝ) (f : ℕ → ℝ) :
    lowerHead s (consHead a f) = consHead (a - s) f := by
  funext n
  by_cases h : n = 0 <;> simp [lowerHead, consHead, h]

/-- Memorylessness of a clock whose first inter-arrival time exceeds `s`. -/
private lemma ringLaw_memoryless {s : ℝ} (hs : 0 ≤ s) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    ringLaw {y | s < y 0 ∧ lowerHead s y ∈ B} = ENNReal.ofReal (Real.exp (-s)) * ringLaw B := by
  classical
  let H : ℝ → ℝ≥0∞ := fun a => ∫⁻ f, B.indicator 1 (consHead a f) ∂ringLaw
  have hInd : Measurable fun p : ℝ × (ℕ → ℝ) => B.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)
      (consHead p.1 p.2) := (measurable_one.indicator hB).comp measurable_consHead
  have hH : Measurable H := hInd.lintegral_prod_right'
  have hset : MeasurableSet {y : ℕ → ℝ | s < y 0 ∧ lowerHead s y ∈ B} :=
    (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      ((measurable_lowerHead.comp (measurable_const.prodMk measurable_id)) hB)
  have hBeq : ringLaw B = ∫⁻ a, expDens a * H a := by
    rw [← lintegral_expMeasure_one hH, ← lintegral_indicator_one hB]
    have := lintegral_infinitePi_head_tail (expMeasure 1)
      (G := fun p => B.indicator 1 (consHead p.1 p.2)) hInd
    simp only [consHead_head_tail] at this
    exact this
  have hG : Measurable fun p : ℝ × (ℕ → ℝ) =>
      if s < p.1 then B.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (consHead (p.1 - s) p.2) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (hInd.comp (by fun_prop : Measurable fun p : ℝ × (ℕ → ℝ) => (p.1 - s, p.2)))
      measurable_const
  have hL : ringLaw {y | s < y 0 ∧ lowerHead s y ∈ B} =
      ∫⁻ a, expDens a * (if s < a then H (a - s) else 0) := by
    have hm : Measurable fun a => if s < a then H (a - s) else 0 :=
      Measurable.ite measurableSet_Ioi (hH.comp (by fun_prop)) measurable_const
    rw [← lintegral_expMeasure_one hm, ← lintegral_indicator_one hset]
    have := lintegral_infinitePi_head_tail (expMeasure 1) hG
    refine Eq.trans ?_ (this.trans ?_)
    · refine lintegral_congr fun y => ?_
      have hy : lowerHead s y = consHead (y 0 - s) (seqTail y) := by
        conv_lhs => rw [← consHead_head_tail y, lowerHead_consHead]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← hy, Pi.one_apply]
      by_cases h : s < y 0 <;> by_cases h' : lowerHead s y ∈ B <;> simp [h, h']
    · refine lintegral_congr fun a => ?_
      by_cases h : s < a
      · simp only [h, ite_true]; rfl
      · simp [h]
  have hEH : Measurable fun a => expDens a * H a := measurable_expDens.mul hH
  rw [hL, hBeq, ← lintegral_const_mul _ hEH,
    ← lintegral_add_right_eq_self (fun a => expDens a * (if s < a then H (a - s) else 0)) s]
  have hae0 : ∀ᵐ a ∂(volume : Measure ℝ), a ≠ 0 := by rw [ae_iff]; simp
  refine lintegral_congr_ae (hae0.mono fun a ha => ?_)
  dsimp only
  rcases lt_trichotomy a 0 with h | h | h
  · simp [expDens, not_le.mpr h, not_lt.mpr h.le]
  · exact absurd h ha
  · simp only [expDens, h, h.le, lt_add_iff_pos_left, ite_true, add_sub_cancel_right,
      (by linarith : (0 : ℝ) ≤ a + s)]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_rev]

private lemma lintegral_expDens_exp {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ a, expDens a * ENNReal.ofReal (Real.exp (-(c * a))) = ENNReal.ofReal (1 / (1 + c)) := by
  have h1 : ∀ a : ℝ, expDens a * ENNReal.ofReal (Real.exp (-(c * a))) =
      (Set.Ici (0 : ℝ)).indicator (fun a => ENNReal.ofReal (Real.exp (-(1 + c) * a))) a := by
    intro a
    by_cases h : 0 ≤ a
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 h)]
      simp only [expDens, h, ite_true]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    · rw [Set.indicator_of_notMem (by simpa using h)]
      simp [expDens, h]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (by linarith : -(1 + c) < 0) 0)
      (ae_of_all _ fun a => (Real.exp_pos _).le),
    integral_exp_mul_Ioi (by linarith : -(1 + c) < 0) 0]
  congr 1
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq]

section Regen

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The joint law of finitely many independent clocks. -/
private noncomputable def clockLaw (J : Type*) [Fintype J] : Measure (J → ℕ → ℝ) :=
  Measure.pi fun _ => ringLaw

private instance instProbClockLaw : IsProbabilityMeasure (clockLaw J) := by
  unfold clockLaw; infer_instance

/-- Clock `j` rings strictly before all other clocks, clock `i` running at rate `r i`. -/
private def Win (r : J → ℝ) (j : J) : Set (J → ℕ → ℝ) :=
  {X | ∀ i, i ≠ j → r i / r j * X j 0 < X i 0}

/-- The clocks seen from the first ring, of clock `j`, onwards. -/
private noncomputable def shiftRes (r : J → ℝ) (j : J) (X : J → ℕ → ℝ) : J → ℕ → ℝ :=
  fun i => if i = j then seqTail (X j) else lowerHead (r i / r j * X j 0) (X i)

omit [Fintype J] in
private lemma measurable_shiftRes (r : J → ℝ) (j : J) : Measurable (shiftRes r j) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i = j
  · simp only [shiftRes, h, ite_true]
    exact measurable_seqTail.comp (measurable_pi_apply j)
  · simp only [shiftRes, h, ite_false]
    exact measurable_lowerHead.comp (Measurable.prodMk (by fun_prop) (measurable_pi_apply i))

omit [Fintype J] [DecidableEq J] in
private lemma measurableSet_Win [Finite J] (r : J → ℝ) (j : J) : MeasurableSet (Win r j) := by
  have : Win r j = ⋂ i, ⋂ _ : i ≠ j, {X | r i / r j * X j 0 < X i 0} := by
    ext X; simp [Win]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt (by fun_prop) (by fun_prop)

/-- **Regeneration at the first ring.** Clock `j` rings first with probability `r j / ∑ r`, and
then the clocks seen from that ring onwards have their original law. -/
private lemma clockLaw_regen {r : J → ℝ} (hr : ∀ j, 0 < r j) (j : J) {B : Set (J → ℕ → ℝ)}
    (hB : MeasurableSet B) :
    clockLaw J (Win r j ∩ shiftRes r j ⁻¹' B) =
      ENNReal.ofReal (r j / ∑ i, r i) * clockLaw J B := by
  classical
  set c : ℝ≥0∞ := ENNReal.ofReal (r j / ∑ i, r i) with hc
  have hsum : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) ⟨j, Finset.mem_univ j⟩
  have hc0 : c ≠ 0 := by
    rw [hc]; exact (ENNReal.ofReal_pos.2 (div_pos (hr j) hsum)).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  set b : ℝ := ∑ i ∈ Finset.univ.erase j, r i / r j with hb
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => (div_pos (hr i) (hr j)).le
  have hbc : 1 / (1 + b) = r j / ∑ i, r i := by
    have : 1 + b = (∑ i, r i) / r j := by
      rw [hb, ← Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_div,
        div_self (hr j).ne']
    rw [this, one_div_div]
  set ν : Measure (J → ℕ → ℝ) := ((clockLaw J).restrict (Win r j)).map (shiftRes r j) with hν
  have hνapp : ∀ {S : Set (J → ℕ → ℝ)}, MeasurableSet S →
      ν S = clockLaw J (Win r j ∩ shiftRes r j ⁻¹' S) := by
    intro S hS
    rw [hν, Measure.map_apply (measurable_shiftRes r j) hS,
      Measure.restrict_apply (measurable_shiftRes r j hS), Set.inter_comm]
  have key : Measure.pi (fun _ : J => ringLaw) = c⁻¹ • ν := by
    refine Measure.pi_eq fun s hs => ?_
    have hS : MeasurableSet (Win r j ∩ shiftRes r j ⁻¹' Set.pi Set.univ s) :=
      (measurableSet_Win r j).inter (measurable_shiftRes r j (MeasurableSet.univ_pi hs))
    rw [smul_apply, hνapp (MeasurableSet.univ_pi hs), smul_eq_mul,
      ← lintegral_indicator_one hS, clockLaw,
      lintegral_pi_update (fun _ : J => ringLaw) j (measurable_one.indicator hS)]
    have hin : ∀ᵐ z ∂ringLaw, (∫⁻ ξ, (Win r j ∩ shiftRes r j ⁻¹' Set.pi Set.univ s).indicator
        (1 : (J → ℕ → ℝ) → ℝ≥0∞) (Function.update ξ j z) ∂(Measure.pi fun _ : J => ringLaw)) =
        (s j).indicator 1 (seqTail z) * (ENNReal.ofReal (Real.exp (-(b * z 0))) *
          ∏ i ∈ Finset.univ.erase j, ringLaw (s i)) := by
      have hpos : ∀ᵐ z ∂ringLaw, 0 < z 0 :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) 0).quasiMeasurePreserving.ae
          ae_pos_expMeasure
      refine hpos.mono fun z hz => ?_
      let U : J → Set (ℕ → ℝ) := fun i =>
        if i = j then Set.univ else
          {y | r i / r j * z 0 < y 0 ∧ lowerHead (r i / r j * z 0) y ∈ s i}
      by_cases hzj : seqTail z ∈ s j
      · have hU : ∀ ξ : J → ℕ → ℝ, Function.update ξ j z ∈
            Win r j ∩ shiftRes r j ⁻¹' Set.pi Set.univ s ↔ ξ ∈ Set.pi Set.univ U := by
          intro ξ
          constructor
          · rintro ⟨h1, h2⟩ i _
            by_cases hij : i = j
            · simp [U, hij]
            · have h1' := h1 i hij
              have h2' := h2 i (Set.mem_univ i)
              simp only [shiftRes, hij, ite_false, Function.update_self,
                Function.update_of_ne hij] at h1' h2'
              simp only [U, hij, ite_false]
              exact ⟨h1', h2'⟩
          · intro h
            refine ⟨fun i hij => ?_, fun i _ => ?_⟩
            · have := h i (Set.mem_univ i)
              simp only [U, hij, ite_false] at this
              simpa [Function.update_of_ne hij] using this.1
            · by_cases hij : i = j
              · subst hij; simpa [shiftRes] using hzj
              · have := h i (Set.mem_univ i)
                simp only [U, hij, ite_false] at this
                simpa [shiftRes, hij, Function.update_of_ne hij] using this.2
        have hUm : ∀ i, MeasurableSet (U i) := by
          intro i
          by_cases hij : i = j
          · simp [U, hij]
          · simp only [U, hij, ite_false]
            exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
              ((measurable_lowerHead.comp (measurable_const.prodMk measurable_id)) (hs i))
        have : ∀ ξ : J → ℕ → ℝ, (Win r j ∩ shiftRes r j ⁻¹' Set.pi Set.univ s).indicator
            (1 : (J → ℕ → ℝ) → ℝ≥0∞) (Function.update ξ j z) =
            (Set.pi Set.univ U).indicator 1 ξ := by
          intro ξ
          by_cases h : ξ ∈ Set.pi Set.univ U
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hU ξ).2 h)]; rfl
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((hU ξ).1 h'))]
        simp_rw [this]
        rw [lintegral_indicator_one (MeasurableSet.univ_pi hUm), Measure.pi_pi,
          Set.indicator_of_mem hzj, Pi.one_apply, one_mul,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have h1 : ringLaw (U j) = 1 := by simp [U]
        rw [h1, one_mul]
        have h2 : ∀ i ∈ Finset.univ.erase j, ringLaw (U i) =
            ENNReal.ofReal (Real.exp (-(r i / r j * z 0))) * ringLaw (s i) := by
          intro i hi
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          simp only [U, hij, ite_false]
          exact ringLaw_memoryless (mul_nonneg (div_pos (hr i) (hr j)).le hz.le) (hs i)
        rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib,
          ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
        congr 3
        rw [hb, Finset.sum_mul, Finset.sum_neg_distrib]
      · rw [Set.indicator_of_notMem hzj, zero_mul]
        refine (lintegral_congr fun ξ => ?_).trans lintegral_zero
        rw [Set.indicator_of_notMem]
        rintro ⟨-, h⟩
        exact hzj (by simpa [shiftRes] using h j (Set.mem_univ j))
    rw [lintegral_congr_ae hin]
    have hE : Measurable fun a : ℝ => ENNReal.ofReal (Real.exp (-(b * a))) := by fun_prop
    have hI : Measurable ((s j).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) := measurable_one.indicator (hs j)
    have hG : Measurable fun p : ℝ × (ℕ → ℝ) => (s j).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) p.2 *
        (ENNReal.ofReal (Real.exp (-(b * p.1))) * ∏ i ∈ Finset.univ.erase j, ringLaw (s i)) :=
      (hI.comp measurable_snd).mul ((hE.comp measurable_fst).mul_const _)
    have := lintegral_infinitePi_head_tail (expMeasure 1) hG
    rw [ringLaw] at *
    rw [this]
    have h3 : ∀ a : ℝ, (∫⁻ f, (s j).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) f *
        (ENNReal.ofReal (Real.exp (-(b * a))) * ∏ i ∈ Finset.univ.erase j,
          (Measure.infinitePi fun _ : ℕ => expMeasure 1) (s i))
          ∂(Measure.infinitePi fun _ : ℕ => expMeasure 1)) =
        ENNReal.ofReal (Real.exp (-(b * a))) *
          ∏ i, (Measure.infinitePi fun _ : ℕ => expMeasure 1) (s i) := by
      intro a
      rw [lintegral_mul_const _ hI, lintegral_indicator_one (hs j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      ring
    simp_rw [h3]
    rw [lintegral_mul_const _ hE, lintegral_expMeasure_one hE, lintegral_expDens_exp hb0, hbc,
      ← hc, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
  have : clockLaw J B = c⁻¹ * ν B := by
    rw [clockLaw, key, smul_apply, smul_eq_mul]
  rw [this, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul, hνapp hB]

end Regen

/-! ### Processes driven by the order of the rings -/

section Process

variable {J σ : Type*} [Fintype J] [DecidableEq J]

/-- The clock configurations for which the process started at `a`, updated by `φ j` when clock
`j` rings, enters `D` within the first `N` rings. -/
private def Hit (r : J → ℝ) (φ : J → σ → σ) (D : Set σ) : ℕ → σ → Set (J → ℕ → ℝ)
  | 0, a => {_X | a ∈ D}
  | N + 1, a => {X | a ∈ D ∨ ∃ j, X ∈ Win r j ∧ shiftRes r j X ∈ Hit r φ D N (φ j a)}

omit [Fintype J] in
private lemma measurableSet_Hit [Finite J] (r : J → ℝ) (φ : J → σ → σ) (D : Set σ) (N : ℕ) (a : σ) :
    MeasurableSet (Hit r φ D N a) := by
  induction N generalizing a with
  | zero => exact MeasurableSet.const _
  | succ N ih =>
    have : Hit r φ D (N + 1) a = {_X | a ∈ D} ∪
        ⋃ j, (Win r j ∩ shiftRes r j ⁻¹' Hit r φ D N (φ j a)) := by
      ext X; simp [Hit]
    rw [this]
    exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun j =>
      (measurableSet_Win r j).inter (measurable_shiftRes r j (ih _)))

omit [Fintype J] in
private lemma Hit_mono (r : J → ℝ) (φ : J → σ → σ) (D : Set σ) (a : σ) :
    Monotone fun N => Hit r φ D N a := by
  refine monotone_nat_of_le_succ fun N => ?_
  induction N generalizing a with
  | zero => exact fun X hX => Or.inl hX
  | succ N ih =>
    rintro X (h | ⟨j, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h1, ih _ h2⟩

private lemma Hit_of_mem {r : J → ℝ} {φ : J → σ → σ} {D : Set σ} {a : σ} (h : a ∈ D) (N : ℕ) :
    clockLaw J (Hit r φ D N a) = 1 := by
  have : Hit r φ D N a = Set.univ := by
    cases N <;> ext X <;> simp [Hit, h]
  rw [this, measure_univ]

omit [Fintype J] in
private lemma Hit_succ_of_notMem {r : J → ℝ} {φ : J → σ → σ} {D : Set σ} {a : σ} (h : a ∉ D)
    (N : ℕ) : Hit r φ D (N + 1) a =
      ⋃ j, (Win r j ∩ shiftRes r j ⁻¹' Hit r φ D N (φ j a)) := by
  ext X; simp [Hit, h]

omit [Fintype J] [DecidableEq J] in
private lemma Win_disjoint {r : J → ℝ} (hr : ∀ j, 0 < r j) :
    Pairwise (Function.onFun Disjoint (Win r)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun X hi hj => ?_
  have h1 := hi j hij.symm
  have h2 := hj i hij
  have hri := hr i
  have hrj := hr j
  rw [div_mul_eq_mul_div, div_lt_iff₀ hri] at h1
  rw [div_mul_eq_mul_div, div_lt_iff₀ hrj] at h2
  linarith [mul_comm (r i) (X j 0), mul_comm (r j) (X i 0)]

/-- First-ring decomposition of the hitting probability. -/
private lemma clockLaw_Hit_succ {r : J → ℝ} (hr : ∀ j, 0 < r j) {φ : J → σ → σ} {D : Set σ}
    {a : σ} (h : a ∉ D) (N : ℕ) : clockLaw J (Hit r φ D (N + 1) a) =
      ∑ j, ENNReal.ofReal (r j / ∑ i, r i) * clockLaw J (Hit r φ D N (φ j a)) := by
  rw [Hit_succ_of_notMem h, measure_iUnion, tsum_fintype]
  · exact Finset.sum_congr rfl fun j _ => clockLaw_regen hr j (measurableSet_Hit r φ D N _)
  · intro i j hij
    exact (Win_disjoint hr hij).mono Set.inter_subset_left Set.inter_subset_left
  · exact fun j => (measurableSet_Win r j).inter
      (measurable_shiftRes r j (measurableSet_Hit r φ D N _))

/-- A nonnegative function which is superharmonic outside `D` and at least one on `D` bounds the
probability of ever entering `D`. -/
private lemma clockLaw_hit_le [Nonempty J] {r : J → ℝ} (hr : ∀ j, 0 < r j) {φ : J → σ → σ}
    {D : Set σ} {I : Set σ} (hI : ∀ a ∈ I, a ∉ D → ∀ j, φ j a ∈ I) {h : σ → ℝ}
    (h0 : ∀ a ∈ I, 0 ≤ h a) (h1 : ∀ a ∈ I, a ∈ D → 1 ≤ h a)
    (hsup : ∀ a ∈ I, a ∉ D → ∑ j, r j * (h (φ j a) - h a) ≤ 0) {a : σ} (ha : a ∈ I) :
    clockLaw J (⋃ N, Hit r φ D N a) ≤ ENNReal.ofReal (h a) := by
  have hR : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  rw [(Hit_mono r φ D a).measure_iUnion]
  refine iSup_le fun N => ?_
  induction N generalizing a with
  | zero =>
    by_cases hD : a ∈ D
    · rw [Hit_of_mem hD]; exact ENNReal.one_le_ofReal.2 (h1 a ha hD)
    · simp [Hit, hD]
  | succ N ih =>
    by_cases hD : a ∈ D
    · rw [Hit_of_mem hD]; exact ENNReal.one_le_ofReal.2 (h1 a ha hD)
    · rw [clockLaw_Hit_succ hr hD]
      calc ∑ j, ENNReal.ofReal (r j / ∑ i, r i) * clockLaw J (Hit r φ D N (φ j a))
          ≤ ∑ j, ENNReal.ofReal (r j / ∑ i, r i) * ENNReal.ofReal (h (φ j a)) :=
            Finset.sum_le_sum fun j _ => by gcongr; exact ih (hI a ha hD j)
        _ = ENNReal.ofReal (∑ j, r j / (∑ i, r i) * h (φ j a)) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            · exact Finset.sum_congr rfl fun j _ =>
                (ENNReal.ofReal_mul (div_pos (hr j) hR).le).symm
            · exact fun j _ => mul_nonneg (div_pos (hr j) hR).le (h0 _ (hI a ha hD j))
        _ ≤ ENNReal.ofReal (h a) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := hsup a ha hD
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at this
            simp only [div_mul_eq_mul_div, ← Finset.sum_div]
            rw [div_le_iff₀ hR]
            linarith

open Classical in
/-- The probability that the process has not met `D` after `N` rings. -/
private noncomputable def alive (r : J → ℝ) (φ : J → σ → σ) (D : Set σ) : ℕ → σ → ℝ
  | 0, a => if a ∈ D then 0 else 1
  | N + 1, a => if a ∈ D then 0 else ∑ j, r j / (∑ i, r i) * alive r φ D N (φ j a)

omit [DecidableEq J] in
private lemma rateProd_le_one [Nonempty J] {r : J → ℝ} (hr : ∀ j, 0 < r j) (l : List J) :
    (l.map fun j => r j / ∑ i, r i).prod ≤ 1 := by
  have hR : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  induction l with
  | nil => simp
  | cons j l ih =>
    have hle : r j / ∑ i, r i ≤ 1 := by
      rw [div_le_one hR]; exact Finset.single_le_sum (fun i _ => (hr i).le) (Finset.mem_univ j)
    have h0 : 0 ≤ (l.map fun j => r j / ∑ i, r i).prod := List.prod_nonneg (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact (div_pos (hr i) hR).le)
    rw [List.map_cons, List.prod_cons]
    exact (mul_le_of_le_one_left h0 hle).trans ih

omit [DecidableEq J] in
private lemma alive_nonneg {r : J → ℝ} (hr : ∀ j, 0 < r j) (φ : J → σ → σ) (D : Set σ) (N : ℕ)
    (a : σ) : 0 ≤ alive r φ D N a := by
  have hR : 0 ≤ ∑ i, r i := Finset.sum_nonneg (fun i _ => (hr i).le)
  induction N generalizing a with
  | zero => simp only [alive]; split_ifs <;> norm_num
  | succ N ih =>
    simp only [alive]; split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (hr j).le hR) (ih _)

omit [DecidableEq J] in
private lemma alive_step [Nonempty J] {r : J → ℝ} (hr : ∀ j, 0 < r j) {φ : J → σ → σ}
    {D I : Set σ} (hI : ∀ a ∈ I, a ∉ D → ∀ j, φ j a ∈ I) {M : ℝ} (hM : 0 ≤ M) {N : ℕ}
    (hN : ∀ n, N ≤ n → ∀ a ∈ I, alive r φ D n a ≤ M) (l : List J) {a : σ} (ha : a ∈ I)
    (hl : l.foldl (fun b j => φ j b) a ∈ D) {n : ℕ} (hn : N ≤ n) :
    alive r φ D (n + l.length) a ≤ M * (1 - (l.map fun j => r j / ∑ i, r i).prod) := by
  classical
  have hR : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  have hprod := rateProd_le_one hr
  have hzero : ∀ (m : ℕ) (b : σ), b ∈ D → alive r φ D m b = 0 := by
    intro m b hb; cases m <;> simp [alive, hb]
  induction l generalizing a with
  | nil =>
    have hl' : a ∈ D := hl
    rw [hzero _ _ hl']
    exact mul_nonneg hM (sub_nonneg.2 (hprod _))
  | cons j l ih =>
    by_cases hD : a ∈ D
    · rw [hzero _ _ hD]; exact mul_nonneg hM (sub_nonneg.2 (hprod _))
    · rw [List.length_cons, ← add_assoc]
      simp only [alive, hD, ite_false]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have h1 := ih (hI a ha hD j) hl
      have h2 : ∑ i ∈ Finset.univ.erase j, r i / (∑ i, r i) * alive r φ D (n + l.length) (φ i a) ≤
          ∑ i ∈ Finset.univ.erase j, r i / (∑ i, r i) * M :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (hN _ (by omega) _ (hI a ha hD i)) (div_pos (hr i) hR).le
      have h3 : ∑ i ∈ Finset.univ.erase j, r i / (∑ i, r i) * M =
          (1 - r j / ∑ i, r i) * M := by
        rw [← Finset.sum_mul, ← Finset.sum_div, eq_sub_of_add_eq (Finset.sum_erase_add _ r
          (Finset.mem_univ j)), sub_div, div_self hR.ne']
      have h4 := mul_le_mul_of_nonneg_left h1 (div_pos (hr j) hR).le
      rw [List.map_cons, List.prod_cons]
      nlinarith [h2, h3, h4]

omit [DecidableEq J] in
private lemma alive_tendsto [Nonempty J] {r : J → ℝ} (hr : ∀ j, 0 < r j) {φ : J → σ → σ}
    {D I : Set σ} (hI : ∀ a ∈ I, a ∉ D → ∀ j, φ j a ∈ I) (l : List J)
    (hl : ∀ a ∈ I, l.foldl (fun b j => φ j b) a ∈ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a ∈ I, alive r φ D N a ≤ ε := by
  have hR : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  set c := (l.map fun j => r j / ∑ i, r i).prod with hc
  have hc0 : 0 < c := List.prod_pos (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact div_pos (hr i) hR)
  have hc1 : 0 ≤ 1 - c := sub_nonneg.2 (rateProd_le_one hr l)
  have key : ∀ k : ℕ, ∀ n, k * l.length ≤ n → ∀ a ∈ I, alive r φ D n a ≤ (1 - c) ^ k := by
    intro k
    induction k with
    | zero =>
      intro n _
      rw [pow_zero]
      induction n with
      | zero => intro b _; simp only [alive]; split_ifs <;> norm_num
      | succ n ih =>
        intro b hb
        simp only [alive]; split_ifs with hD
        · norm_num
        · calc ∑ j, r j / (∑ i, r i) * alive r φ D n (φ j b)
              ≤ ∑ j, r j / (∑ i, r i) * 1 := Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (ih (by omega) _ (hI b hb hD j))
                  (div_pos (hr j) hR).le
            _ = 1 := by rw [← Finset.sum_mul, ← Finset.sum_div, div_self hR.ne', one_mul]
    | succ k ih =>
      intro n hn a ha
      have hn' : k * l.length ≤ n - l.length := by
        have : (k + 1) * l.length = k * l.length + l.length := by ring
        omega
      have hn'' : n = (n - l.length) + l.length := by
        have : (k + 1) * l.length = k * l.length + l.length := by ring
        omega
      rw [hn'', pow_succ]
      exact alive_step hr hI (pow_nonneg hc1 k) ih l ha (hl a ha) hn'
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by linarith : 1 - c < 1)
  exact ⟨k * l.length, fun a ha => (key k _ le_rfl a ha).trans hk.le⟩

/-- A nonnegative function which is superharmonic outside `D ∪ Z` and at least one on `Z` bounds
the probability of never entering `D`, if a fixed sequence of rings leads into `D ∪ Z`. -/
private lemma le_clockLaw_hit [Nonempty J] {r : J → ℝ} (hr : ∀ j, 0 < r j) {φ : J → σ → σ}
    {D Z I : Set σ} (hI : ∀ a ∈ I, a ∉ D → ∀ j, φ j a ∈ I) {g : σ → ℝ}
    (h0 : ∀ a ∈ I, 0 ≤ g a) (h1 : ∀ a ∈ I, a ∈ Z → 1 ≤ g a)
    (hsup : ∀ a ∈ I, a ∉ D → a ∉ Z → ∑ j, r j * (g (φ j a) - g a) ≤ 0) (l : List J)
    (hl : ∀ a ∈ I, l.foldl (fun b j => φ j b) a ∈ D ∪ Z) {a : σ} (ha : a ∈ I) :
    ENNReal.ofReal (1 - g a) ≤ clockLaw J (⋃ N, Hit r φ D N a) := by
  have hR : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  have hstep : ∀ N, ∀ a ∈ I, 1 - (clockLaw J).real (Hit r φ D N a) ≤
      g a + alive r φ (D ∪ Z) N a := by
    intro N
    induction N with
    | zero =>
      intro a ha
      by_cases hD : a ∈ D
      · rw [measureReal_def, Hit_of_mem hD]
        simpa [alive, hD] using h0 a ha
      · by_cases hZ : a ∈ Z
        · have := h1 a ha hZ
          simpa [alive, hZ, Hit, hD] using this
        · simpa [alive, hZ, Hit, hD] using h0 a ha
    | succ N ih =>
      intro a ha
      by_cases hD : a ∈ D
      · rw [measureReal_def, Hit_of_mem hD]
        simpa [alive, hD] using h0 a ha
      · by_cases hZ : a ∈ Z
        · have h2 := h1 a ha hZ
          have h3 : 0 ≤ (clockLaw J).real (Hit r φ D (N + 1) a) := measureReal_nonneg
          simp only [alive, Set.mem_union, hZ, or_true, ite_true]
          linarith
        · have hrec : (clockLaw J).real (Hit r φ D (N + 1) a) =
              ∑ j, r j / (∑ i, r i) * (clockLaw J).real (Hit r φ D N (φ j a)) := by
            rw [measureReal_def, clockLaw_Hit_succ hr hD, ENNReal.toReal_sum]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos (hr j) hR).le]; rfl
            · exact fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
          simp only [alive, Set.mem_union, hZ, hD, or_false, ite_false, hrec]
          have hone : ∑ j, r j / ∑ i, r i = 1 := by rw [← Finset.sum_div, div_self hR.ne']
          have h2 : ∑ j, r j / (∑ i, r i) * (1 - (clockLaw J).real (Hit r φ D N (φ j a))) ≤
              ∑ j, r j / (∑ i, r i) * (g (φ j a) + alive r φ (D ∪ Z) N (φ j a)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _ (hI a ha hD j))
              (div_pos (hr j) hR).le
          have h3 : ∑ j, r j / (∑ i, r i) * g (φ j a) ≤ g a := by
            have := hsup a ha hD hZ
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at this
            simp only [div_mul_eq_mul_div, ← Finset.sum_div]
            rw [div_le_iff₀ hR]
            linarith
          simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_one,
            hone] at h2
          linarith
  have hmain : ∀ ε : ℝ, 0 < ε → 1 - g a - ε ≤ (clockLaw J).real (⋃ N, Hit r φ D N a) := by
    intro ε hε
    obtain ⟨N, hN⟩ := alive_tendsto hr (D := D ∪ Z)
      (fun a ha hD j => hI a ha (fun h => hD (Or.inl h)) j) l hl hε
    have h2 := hstep N a ha
    have h3 := hN a ha
    have h4 : (clockLaw J).real (Hit r φ D N a) ≤ (clockLaw J).real (⋃ N, Hit r φ D N a) :=
      measureReal_mono (Set.subset_iUnion (fun N => Hit r φ D N a) N)
    linarith
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (le_of_forall_sub_le hmain)

end Process

/-! ### The contact process on finitely many clocks -/

section Contact

/-- A clock: either an arrow clock or the recovery clock of a vertex. -/
private abbrev Clk := EdgeIdx ⊕ List ℕ

/-- The infecting endpoint of an arrow. -/
private def esrc (e : EdgeIdx) : List ℕ := if e.2.2 then e.1 else e.1 ++ [e.2.1]

/-- The infected endpoint of an arrow. -/
private def edst (e : EdgeIdx) : List ℕ := if e.2.2 then e.1 ++ [e.2.1] else e.1

private lemma esrc_ne_edst (e : EdgeIdx) : esrc e ≠ edst e := by
  obtain ⟨u, i, b⟩ := e
  cases b <;> simp [esrc, edst]

/-- The rate of a clock. -/
private def rate (lam : ℝ) : Clk → ℝ
  | .inl _ => lam
  | .inr _ => 1

private lemma rate_pos {lam : ℝ} (h : 0 < lam) (c : Clk) : 0 < rate lam c := by
  cases c <;> simp [rate, h]

/-- States: the infected vertices, and the vertices infected so far. -/
private abbrev St := Finset (List ℕ) × Finset (List ℕ)

/-- The update of the state when a clock rings. -/
private def upd : Clk → St → St
  | .inl e, s => if esrc e ∈ s.1 then (insert (edst e) s.1, insert (edst e) s.2) else s
  | .inr v, s => (s.1.erase v, s.2)

/-- The states with an infected vertex in `tgt`. -/
private def tgtS (tgt : Set (List ℕ)) : Set St := {s | ∃ v ∈ s.1, v ∈ tgt}

variable {F : Finset Clk}

/-- The ring times of a clock. -/
private def rings (r : F → ℝ) (X : F → ℕ → ℝ) (c : Clk) : Set ℝ :=
  {t | ∃ (h : c ∈ F) (n : ℕ), t = (∑ k ∈ Finset.range (n + 1), X ⟨c, h⟩ k) / r ⟨c, h⟩}

/-- Infection chains from a vertex infected at time `s` to the set `tgt`, arriving by time `H`. -/
private inductive TC (R : Clk → Set ℝ) (tgt : Set (List ℕ)) (H : ℝ) : List ℕ → ℝ → Prop
  | last {v : List ℕ} {s t : ℝ} (e : EdgeIdx) (hv : esrc e = v) (ht : t ∈ R (.inl e))
      (hst : s ≤ t) (hH : t ≤ H) (hrec : ∀ t' ∈ R (.inr v), ¬ (s < t' ∧ t' < t))
      (hd : edst e ∈ tgt) : TC R tgt H v s
  | cons {v : List ℕ} {s t : ℝ} (e : EdgeIdx) (hv : esrc e = v) (ht : t ∈ R (.inl e))
      (hst : s ≤ t) (hH : t ≤ H) (hrec : ∀ t' ∈ R (.inr v), ¬ (s < t' ∧ t' < t))
      (h : TC R tgt H (edst e) t) : TC R tgt H v s

variable {r : F → ℝ}

private lemma sum_shiftRes_self (j : F) (X : F → ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), shiftRes r j X j k =
      ∑ k ∈ Finset.range (n + 2), X j k - X j 0 := by
  rw [Finset.sum_range_succ' _ (n + 1)]
  simp [shiftRes, seqTail]

private lemma sum_shiftRes_ne {i j : F} (h : i ≠ j) (X : F → ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), shiftRes r j X i k =
      ∑ k ∈ Finset.range (n + 1), X i k - r i / r j * X j 0 := by
  rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ n]
  simp only [shiftRes, h, ite_false, lowerHead]
  simp
  ring

private lemma shiftRes_pos {X : F → ℕ → ℝ} (hX : ∀ i k, 0 < X i k) {j : F}
    (hj : X ∈ Win r j) (i : F) (k : ℕ) : 0 < shiftRes r j X i k := by
  by_cases h : i = j
  · simp only [shiftRes, h, ite_true, seqTail]; exact hX _ _
  · simp only [shiftRes, h, ite_false, lowerHead]
    split_ifs
    · linarith [hj i h]
    · exact hX _ _

private lemma le_ring {X : F → ℕ → ℝ} (hX : ∀ i k, 0 < X i k) (i : F) (n : ℕ) :
    X i 0 ≤ ∑ k ∈ Finset.range (n + 1), X i k :=
  Finset.single_le_sum (f := fun k => X i k) (fun k _ => (hX i k).le) (by simp)

private lemma rings_shift (hr : ∀ j, 0 < r j) {X : F → ℕ → ℝ} (hX : ∀ i k, 0 < X i k) {j : F}
    (hj : X ∈ Win r j) {c : Clk} {t : ℝ} (ht : t ∈ rings r X c) :
    (c = j.1 ∧ t = X j 0 / r j) ∨
      (X j 0 / r j < t ∧ t - X j 0 / r j ∈ rings r (shiftRes r j X) c) := by
  obtain ⟨hc, n, rfl⟩ := ht
  by_cases h : (⟨c, hc⟩ : F) = j
  · subst h
    cases n with
    | zero => left; simp
    | succ n =>
      right
      have h1 : 0 < ∑ k ∈ Finset.range (n + 1), X ⟨c, hc⟩ (k + 1) :=
        Finset.sum_pos (fun k _ => hX _ _) (by simp)
      have h2 := Finset.sum_range_succ' (X ⟨c, hc⟩) (n + 1)
      refine ⟨?_, hc, n, ?_⟩
      · exact div_lt_div_of_pos_right (by linarith) (hr _)
      · rw [sum_shiftRes_self, sub_div]
  · right
    have h1 := hj _ h
    have h2 := le_ring hX ⟨c, hc⟩ n
    have h3 : X j 0 / r j = r ⟨c, hc⟩ / r j * X j 0 / r ⟨c, hc⟩ := by
      have := (hr j).ne'
      have := (hr ⟨c, hc⟩).ne'
      field_simp
    refine ⟨?_, hc, n, ?_⟩
    · rw [h3]; exact div_lt_div_of_pos_right (by linarith) (hr _)
    · rw [sum_shiftRes_ne h, sub_div, ← h3]

private lemma rings_unshift (hr : ∀ j, 0 < r j) {X : F → ℕ → ℝ} (hX : ∀ i k, 0 < X i k) {j : F}
    (hj : X ∈ Win r j) {c : Clk} {t : ℝ} (ht : t ∈ rings r (shiftRes r j X) c) :
    0 < t ∧ t + X j 0 / r j ∈ rings r X c := by
  obtain ⟨hc, n, rfl⟩ := ht
  refine ⟨div_pos (Finset.sum_pos (fun k _ => shiftRes_pos hX hj _ _) (by simp)) (hr _), ?_⟩
  by_cases h : (⟨c, hc⟩ : F) = j
  · subst h
    refine ⟨hc, n + 1, ?_⟩
    rw [sum_shiftRes_self, sub_div]; ring
  · refine ⟨hc, n, ?_⟩
    have h3 : X j 0 / r j = r ⟨c, hc⟩ / r j * X j 0 / r ⟨c, hc⟩ := by
      have := (hr j).ne'
      have := (hr ⟨c, hc⟩).ne'
      field_simp
    rw [sum_shiftRes_ne h, sub_div, ← h3]; ring

private lemma first_ring_mem (j : F) (X : F → ℕ → ℝ) : X j 0 / r j ∈ rings r X j.1 :=
  ⟨j.2, 0, by simp⟩

private lemma TC_shift (hr : ∀ j, 0 < r j) {X : F → ℕ → ℝ} (hX : ∀ i k, 0 < X i k) {j : F}
    (hj : X ∈ Win r j) {tgt : Set (List ℕ)} {H : ℝ} {v : List ℕ} {s : ℝ}
    (h : TC (rings r X) tgt H v s)
    (hs : X j 0 / r j < s ∨ (X j 0 / r j ≤ s ∧ ∀ e, j.1 = .inl e → esrc e ≠ v)) :
    TC (rings r (shiftRes r j X)) tgt (H - X j 0 / r j) v (s - X j 0 / r j) := by
  have key : ∀ {e : EdgeIdx} {v : List ℕ} {s t : ℝ}, esrc e = v → t ∈ rings r X (.inl e) → s ≤ t →
      (X j 0 / r j < s ∨ (X j 0 / r j ≤ s ∧ ∀ e, j.1 = .inl e → esrc e ≠ v)) →
      X j 0 / r j < t ∧ t - X j 0 / r j ∈ rings r (shiftRes r j X) (.inl e) := by
    intro e v s t hv ht hst hs
    rcases rings_shift hr hX hj ht with ⟨h1, h2⟩ | h
    · rcases hs with hs | ⟨-, hs⟩
      · exact absurd h2 (by linarith : X j 0 / r j < t).ne'
      · exact absurd hv (hs e h1.symm)
    · exact h
  induction h with
  | last e hv ht hst hH hrec hd =>
    obtain ⟨h1, h2⟩ := key hv ht hst hs
    exact .last e hv h2 (by linarith) (by linarith) (fun t' ht' ⟨h3, h4⟩ =>
      hrec _ (rings_unshift hr hX hj ht').2 ⟨by linarith, by linarith⟩) hd
  | cons e hv ht hst hH hrec _ ih =>
    obtain ⟨h1, h2⟩ := key hv ht hst hs
    exact .cons e hv h2 (by linarith) (by linarith) (fun t' ht' ⟨h3, h4⟩ =>
      hrec _ (rings_unshift hr hX hj ht').2 ⟨by linarith, by linarith⟩) (ih (Or.inl h1))

private lemma TC_unshift (hr : ∀ j, 0 < r j) {X : F → ℕ → ℝ} (hX : ∀ i k, 0 < X i k) {j : F}
    (hj : X ∈ Win r j) {tgt : Set (List ℕ)} {H : ℝ} {v : List ℕ} {s : ℝ} (hs : 0 ≤ s)
    (h : TC (rings r (shiftRes r j X)) tgt H v s) :
    TC (rings r X) tgt (H + X j 0 / r j) v (s + X j 0 / r j) := by
  have key : ∀ {v : List ℕ} {s t : ℝ}, 0 ≤ s →
      (∀ t' ∈ rings r (shiftRes r j X) (.inr v), ¬ (s < t' ∧ t' < t)) →
      ∀ t' ∈ rings r X (.inr v), ¬ (s + X j 0 / r j < t' ∧ t' < t + X j 0 / r j) := by
    intro v s t hs hrec t' ht' ⟨h3, h4⟩
    rcases rings_shift hr hX hj ht' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · exact hrec _ h2 ⟨by linarith, by linarith⟩
  induction h with
  | last e hv ht hst hH hrec hd =>
    exact .last e hv (rings_unshift hr hX hj ht).2 (by linarith) (by linarith) (key hs hrec) hd
  | cons e hv ht hst hH hrec _ ih =>
    exact .cons e hv (rings_unshift hr hX hj ht).2 (by linarith) (by linarith) (key hs hrec)
      (ih (hs.trans hst))

end Contact

section Contact

variable {F : Finset Clk}

variable {r : F → ℝ}

/-- If the process enters `tgt`, then either `s` already contains a vertex of `tgt` or there is an
infection chain from `s` to `tgt`. -/
private lemma exists_TC_of_Hit (hr : ∀ j, 0 < r j) (tgt : Set (List ℕ)) (N : ℕ)
    {X : F → ℕ → ℝ} (hX : ∀ i k, 0 < X i k) {s : St}
    (h : X ∈ Hit r (fun j : F => upd j.1) (tgtS tgt) N s) :
    (∃ v ∈ s.1, v ∈ tgt) ∨ ∃ v ∈ s.1, ∃ H, TC (rings r X) tgt H v 0 := by
  induction N generalizing X s with
  | zero => exact Or.inl h
  | succ N ih =>
    rcases h with h | ⟨j, hj, h⟩
    · exact Or.inl h
    have ht0 : 0 < X j 0 / r j := div_pos (hX _ _) (hr _)
    have hfirst : ∀ c, ∀ t' ∈ rings r X c, ¬ (0 < t' ∧ t' < X j 0 / r j) := by
      rintro c t' ht' ⟨-, h4⟩
      rcases rings_shift hr hX hj ht' with ⟨-, h2⟩ | ⟨h1, -⟩ <;> linarith
    rcases ih (shiftRes_pos hX hj) h with ⟨v, hv, hvt⟩ | ⟨v, hv, H, hH⟩
    · by_cases hvs : v ∈ s.1
      · exact Or.inl ⟨v, hvs, hvt⟩
      · right
        rcases hjc : j.1 with e | u
        · simp only [hjc, upd] at hv
          split_ifs at hv with he
          · rcases Finset.mem_insert.1 hv with rfl | hv
            · exact ⟨_, he, X j 0 / r j, .last e rfl (hjc ▸ first_ring_mem j X) ht0.le le_rfl
                (hfirst _) hvt⟩
            · exact absurd hv hvs
          · exact absurd hv hvs
        · simp only [hjc, upd] at hv
          exact absurd (Finset.mem_of_mem_erase hv) hvs
    · right
      have h2 := TC_unshift hr hX hj le_rfl hH
      rw [zero_add] at h2
      by_cases hvs : v ∈ s.1
      · refine ⟨v, hvs, H + X j 0 / r j, ?_⟩
        have hjv : j.1 ≠ .inr v := by
          intro hjc
          simp [hjc, upd] at hv
        have hrec' : ∀ t, (∀ t' ∈ rings r X (.inr v), ¬ (X j 0 / r j < t' ∧ t' < t)) →
            ∀ t' ∈ rings r X (.inr v), ¬ (0 < t' ∧ t' < t) := by
          rintro t hrec t' ht' ⟨-, h4⟩
          rcases rings_shift hr hX hj ht' with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hjv h1.symm
          · exact hrec _ ht' ⟨h1, h4⟩
        cases h2 with
        | last e hv ht hst hH hrec hd =>
          exact .last e hv ht (ht0.le.trans hst) hH (hrec' _ hrec) hd
        | cons e hv ht hst hH hrec h =>
          exact .cons e hv ht (ht0.le.trans hst) hH (hrec' _ hrec) h
      · rcases hjc : j.1 with e | u
        · simp only [hjc, upd] at hv
          split_ifs at hv with he
          · rcases Finset.mem_insert.1 hv with rfl | hv
            · have hH0 : X j 0 / r j ≤ H + X j 0 / r j := by
                cases h2 with
                | last e hv ht hst hH hrec hd => exact hst.trans hH
                | cons e hv ht hst hH hrec h => exact hst.trans hH
              exact ⟨_, he, H + X j 0 / r j, .cons e rfl (hjc ▸ first_ring_mem j X) ht0.le hH0
                (hfirst _) h2⟩
            · exact absurd hv hvs
          · exact absurd hv hvs
        · simp only [hjc, upd] at hv
          exact absurd (Finset.mem_of_mem_erase hv) hvs

end Contact

section Contact

variable {F : Finset Clk}

variable {r : F → ℝ}

/-- Positive clock configurations where either `s` already meets `tgt`, or an infection chain to
`tgt` finishes before clock `i` has rung `c i + 1` times for some budget `∑ i, c i ≤ N`. -/
private def Chained (r : F → ℝ) (tgt : Set (List ℕ)) (N : ℕ) (s : St) : Set (F → ℕ → ℝ) :=
  {X | (∀ i k, 0 < X i k) ∧ ((∃ v ∈ s.1, v ∈ tgt) ∨ ∃ v ∈ s.1, ∃ H, TC (rings r X) tgt H v 0 ∧
    ∃ c : F → ℕ, ∑ i, c i ≤ N ∧ ∀ i, H < (∑ k ∈ Finset.range (c i + 1), X i k) / r i)}

private lemma Chained_step (hr : ∀ j, 0 < r j) (tgt : Set (List ℕ)) (N : ℕ) {X : F → ℕ → ℝ}
    {s : St} (h : X ∈ Chained r tgt (N + 1) s) (hs : s ∉ tgtS tgt) {j : F} (hj : X ∈ Win r j) :
    shiftRes r j X ∈ Chained r tgt N (upd j.1 s) := by
  obtain ⟨hX, h⟩ := h
  refine ⟨shiftRes_pos hX hj, ?_⟩
  rcases h with h | ⟨v, hv, H, hH, c, hcN, hc⟩
  · exact absurd h hs
  have ht0 : 0 < X j 0 / r j := div_pos (hX _ _) (hr _)
  have hge : ∀ c, ∀ t' ∈ rings r X c, X j 0 / r j ≤ t' := by
    intro c t' ht'
    rcases rings_shift hr hX hj ht' with ⟨-, h2⟩ | ⟨h1, -⟩ <;> linarith
  -- the counts for the shifted clocks
  have hcount : X j 0 / r j ≤ H → ∃ c' : F → ℕ, ∑ i, c' i ≤ N ∧ ∀ i, H - X j 0 / r j <
      (∑ k ∈ Finset.range (c' i + 1), shiftRes r j X i k) / r i := by
    intro hH0
    have hcj : c j ≠ 0 := by
      intro h0
      have := hc j
      rw [h0] at this
      simp at this
      linarith
    refine ⟨fun i => if i = j then c j - 1 else c i, ?_, fun i => ?_⟩
    · have h1 : ∑ i, c i = c j + ∑ i ∈ Finset.univ.erase j, c i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      have h2 : ∑ i, (if i = j then c j - 1 else c i) =
          (c j - 1) + ∑ i ∈ Finset.univ.erase j, c i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [ite_true]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [h2]; omega
    · by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        have h3 : c i - 1 + 2 = c i + 1 := by omega
        rw [sum_shiftRes_self, h3, sub_div]
        linarith [hc i]
      · simp only [hij, ite_false]
        have h3 : X j 0 / r j = r i / r j * X j 0 / r i := by
          have := (hr j).ne'
          have := (hr i).ne'
          field_simp
        rw [sum_shiftRes_ne hij, sub_div, ← h3]
        linarith [hc i]
  -- the vertex `v` stays infected if the first arrow comes later
  have hstay : ∀ {t : ℝ}, X j 0 / r j < t → (∀ t' ∈ rings r X (.inr v), ¬ (0 < t' ∧ t' < t)) →
      v ∈ (upd j.1 s).1 := by
    intro t ht hrec
    rcases hjc : j.1 with e | u
    · simp only [upd]
      split_ifs
      · exact Finset.mem_insert_of_mem hv
      · exact hv
    · simp only [upd]
      refine Finset.mem_erase.2 ⟨?_, hv⟩
      rintro rfl
      exact hrec _ (hjc ▸ first_ring_mem j X) ⟨ht0, ht⟩
  have hnew : ∀ {e : EdgeIdx}, esrc e = v → j.1 = .inl e → edst e ∈ (upd j.1 s).1 := by
    intro e he hje
    simp only [hje, upd, he, hv, ite_true]
    exact Finset.mem_insert_self _ _
  cases hH with
  | @last _ _ t e hv' ht hst hH hrec hd =>
    rcases rings_shift hr hX hj ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨_, hnew hv' h1.symm, hd⟩
    · refine Or.inr ⟨v, hstay h1 hrec, H - X j 0 / r j, ?_, hcount (h1.le.trans hH)⟩
      exact .last e hv' h2 (by linarith) (by linarith) (fun t' ht' ⟨h3, h4⟩ =>
        hrec _ (rings_unshift hr hX hj ht').2 ⟨by linarith, by linarith⟩) hd
  | @cons _ _ t e hv' ht hst hH hrec h =>
    rcases rings_shift hr hX hj ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inr ⟨_, hnew hv' h1.symm, H - X j 0 / r j, ?_, hcount (h2 ▸ hH)⟩
      have := TC_shift hr hX hj h (Or.inr ⟨h2.ge, fun e' he' => ?_⟩)
      · rwa [h2, sub_self] at this
      · have : e' = e := by rw [← h1] at he'; exact (Sum.inl.inj he').symm
        rw [this]; exact esrc_ne_edst e
    · refine Or.inr ⟨v, hstay h1 hrec, H - X j 0 / r j, ?_, hcount (h1.le.trans hH)⟩
      exact .cons e hv' h2 (by linarith) (by linarith) (fun t' ht' ⟨h3, h4⟩ =>
        hrec _ (rings_unshift hr hX hj ht').2 ⟨by linarith, by linarith⟩)
        (TC_shift hr hX hj h (Or.inl h1))

private lemma ae_exists_Win [Nonempty F] (hr : ∀ j, 0 < r j) :
    ∀ᵐ X ∂(clockLaw F), ∃ j, X ∈ Win r j := by
  have hR : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  have h1 : clockLaw F (⋃ j, Win r j) = 1 := by
    rw [measure_iUnion (Win_disjoint hr) (measurableSet_Win r), tsum_fintype]
    have : ∀ j, clockLaw F (Win r j) = ENNReal.ofReal (r j / ∑ i, r i) := by
      intro j
      have := clockLaw_regen hr j (B := Set.univ) MeasurableSet.univ
      simpa using this
    simp_rw [this]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (div_pos (hr j) hR).le), ← Finset.sum_div,
      div_self hR.ne', ENNReal.ofReal_one]
  have h2 := (prob_compl_eq_zero_iff (MeasurableSet.iUnion fun j => measurableSet_Win r j)).2 h1
  rw [ae_iff]
  convert h2 using 2
  ext X; simp

/-- Almost surely, an infection chain to `tgt` leads the process into `tgt`. -/
private lemma Chained_diff_Hit [Nonempty F] (hr : ∀ j, 0 < r j) (tgt : Set (List ℕ)) (N : ℕ)
    (s : St) :
    clockLaw F (Chained r tgt N s \ Hit r (fun j : F => upd j.1) (tgtS tgt) N s) = 0 := by
  induction N generalizing s with
  | zero =>
    refine measure_mono_null (fun X hX => ?_) (measure_empty)
    obtain ⟨⟨hX, h⟩, h'⟩ := hX
    rcases h with h | ⟨v, hv, H, hH, c, hcN, hc⟩
    · exact h' h
    · have hc0 : ∀ i, c i = 0 := by
        intro i
        have := Finset.single_le_sum (f := c) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hno : ∀ c', ∀ t ∈ rings r X c', ¬ t ≤ H := by
        rintro c' t ⟨hc', n, rfl⟩ hle
        have h1 := hc ⟨c', hc'⟩
        rw [hc0] at h1
        simp only [zero_add, Finset.sum_range_one] at h1
        have h2 := div_le_div_of_nonneg_right (le_ring hX ⟨c', hc'⟩ n) (hr ⟨c', hc'⟩).le
        linarith
      cases hH with
      | last e hv ht hst hH hrec hd => exact absurd hH (hno _ _ ht)
      | cons e hv ht hst hH hrec h => exact absurd hH (hno _ _ ht)
  | succ N ih =>
    by_cases hs : s ∈ tgtS tgt
    · refine measure_mono_null (fun X hX => ?_) (measure_empty)
      exact hX.2 (Or.inl hs)
    have hsub : Chained r tgt (N + 1) s \ Hit r (fun j : F => upd j.1) (tgtS tgt) (N + 1) s ⊆
        {X | ¬ ∃ j, X ∈ Win r j} ∪ ⋃ j, (Win r j ∩ shiftRes r j ⁻¹'
          (toMeasurable (clockLaw F) (Chained r tgt N (upd j.1 s) \
            Hit r (fun j : F => upd j.1) (tgtS tgt) N (upd j.1 s)))) := by
      rintro X ⟨h1, h2⟩
      by_cases hw : ∃ j, X ∈ Win r j
      · right
        obtain ⟨j, hj⟩ := hw
        refine Set.mem_iUnion.2 ⟨j, hj, subset_toMeasurable _ _
          ⟨Chained_step hr tgt N h1 hs hj, fun h => h2 (Or.inr ⟨j, hj, h⟩)⟩⟩
      · exact Or.inl hw
    refine measure_mono_null hsub (measure_union_null ?_ (measure_iUnion_null fun j => ?_))
    · exact ae_iff.1 (ae_exists_Win hr)
    · rw [clockLaw_regen hr j (measurableSet_toMeasurable _ _), measure_toMeasurable, ih, mul_zero]

end Contact

/-! ### Trees and their clocks -/

/-- Offspring counts, indexed by the vertices of the infinite tree. -/
private abbrev Tr := List ℕ → ℕ

/-- The subtree of the `i`-th child of the root. -/
private def sub (i : ℕ) (t : Tr) : Tr := fun v => t (i :: v)

/-- The subtree of the vertex `v`. -/
private def subAt (v : List ℕ) (t : Tr) : Tr := fun w => t (v ++ w)

@[simp] private lemma subAt_nil (t : Tr) : subAt [] t = t := rfl

private lemma subAt_cons (i : ℕ) (v : List ℕ) (t : Tr) : subAt (i :: v) t = subAt v (sub i t) := rfl

private lemma subAt_append (v w : List ℕ) (t : Tr) : subAt (v ++ w) t = subAt w (subAt v t) := by
  funext x; simp [subAt, List.append_assoc]

private lemma subAt_snoc (v : List ℕ) (i : ℕ) (t : Tr) :
    subAt (v ++ [i]) t = sub i (subAt v t) := by
  rw [subAt_append]; rfl

/-- `v` is a vertex of the tree in which the root of `t` keeps the children `ch t`. -/
private def IsV (ch : Tr → Finset ℕ) : Tr → List ℕ → Prop
  | _, [] => True
  | t, i :: v => i ∈ ch t ∧ IsV ch (sub i t) v

private lemma IsV_append {ch : Tr → Finset ℕ} {t : Tr} {v w : List ℕ} :
    IsV ch t (v ++ w) ↔ IsV ch t v ∧ IsV ch (subAt v t) w := by
  induction v generalizing t with
  | nil => simp [IsV]
  | cons i v ih => simp only [List.cons_append, IsV, ih, subAt_cons, and_assoc]

private lemma IsV_snoc {ch : Tr → Finset ℕ} {t : Tr} {v : List ℕ} {i : ℕ} :
    IsV ch t (v ++ [i]) ↔ IsV ch t v ∧ i ∈ ch (subAt v t) := by
  rw [IsV_append]; simp [IsV]

/-- The clock of the subtree of the child `i`, as a clock of the tree. -/
private def shc (i : ℕ) : Clk → Clk
  | .inl e => .inl (i :: e.1, e.2)
  | .inr v => .inr (i :: v)

private lemma shc_injective (i : ℕ) : Function.Injective (shc i) := by
  rintro (⟨u, k, b⟩ | v) (⟨u', k', b'⟩ | v') h <;> simp_all [shc]

/-- The arrow clock from the root to the child `i`. -/
private def dn (i : ℕ) : Clk := .inl ([], i, true)

/-- The arrow clock from the child `i` to the root. -/
private def up (i : ℕ) : Clk := .inl ([], i, false)

open Classical in
/-- The clocks of the tree up to depth `n`. -/
private noncomputable def clocks (ch : Tr → Finset ℕ) : ℕ → Tr → Finset Clk
  | 0, _ => {.inr []}
  | n + 1, t => insert (.inr []) ((ch t).biUnion fun i =>
      insert (dn i) (insert (up i) ((clocks ch n (sub i t)).image (shc i))))

private lemma root_mem_clocks (ch : Tr → Finset ℕ) (n : ℕ) (t : Tr) :
    (.inr [] : Clk) ∈ clocks ch n t := by
  cases n <;> simp [clocks]

/-- Sums over the clocks, split along the children of the root. -/
private lemma sum_clocks_succ (ch : Tr → Finset ℕ) (n : ℕ) (t : Tr) (f : Clk → ℝ) :
    ∑ c ∈ clocks ch (n + 1) t, f c = f (.inr []) + ∑ i ∈ ch t, (f (dn i) + f (up i) +
      ∑ c ∈ clocks ch n (sub i t), f (shc i c)) := by
  classical
  have h1 : ∀ i, up i ∉ (clocks ch n (sub i t)).image (shc i) := by
    intro i h
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h
    rcases c with ⟨u, k, b⟩ | v <;> simp [shc, up] at hc
  have h2 : ∀ i, dn i ∉ insert (up i) ((clocks ch n (sub i t)).image (shc i)) := by
    intro i h
    rcases Finset.mem_insert.1 h with h | h
    · simp [dn, up] at h
    · obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h
      rcases c with ⟨u, k, b⟩ | v <;> simp [shc, dn] at hc
  rw [clocks, Finset.sum_insert, Finset.sum_biUnion]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_insert (h2 i), Finset.sum_insert (h1 i),
      Finset.sum_image fun a _ b _ h => shc_injective i h, add_assoc]
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 fun c hi hj => hij ?_
    simp only [Finset.mem_insert, Finset.mem_image] at hi hj
    rcases hi with rfl | rfl | ⟨a, -, rfl⟩ <;> rcases hj with hj | hj | ⟨b, -, hj⟩
    · simpa [dn] using hj
    · simp [dn, up] at hj
    · rcases b with ⟨u, k, b⟩ | v <;> simp [shc, dn] at hj
    · simp [dn, up] at hj
    · simpa [up] using hj
    · rcases b with ⟨u, k, b⟩ | v <;> simp [shc, up] at hj
    · rcases a with ⟨u, k, b⟩ | v <;> simp [shc, dn] at hj
    · rcases a with ⟨u, k, b⟩ | v <;> simp [shc, up] at hj
    · rcases a with ⟨u, k, _⟩ | v <;> rcases b with ⟨u', k', _⟩ | v' <;>
        simp only [shc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, List.cons.injEq,
          reduceCtorEq] at hj
      · exact hj.1.1.symm
      · exact hj.1.symm
  · simp only [Finset.mem_biUnion, not_exists, not_and, Finset.mem_insert, Finset.mem_image]
    rintro i - (h | h | ⟨c, -, hc⟩)
    · simp [dn] at h
    · simp [up] at h
    · rcases c with ⟨u, k, b⟩ | v <;> simp [shc] at hc

private lemma inr_mem_clocks {ch : Tr → Finset ℕ} {n : ℕ} {t : Tr} {v : List ℕ} :
    (.inr v : Clk) ∈ clocks ch n t ↔ v.length ≤ n ∧ IsV ch t v := by
  classical
  induction n generalizing t v with
  | zero => cases v <;> simp [clocks, IsV]
  | succ n ih =>
    simp only [clocks, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, dn, up]
    cases v with
    | nil => simp [IsV]
    | cons j v =>
      simp only [reduceCtorEq, false_or, Sum.inr.injEq, IsV, List.length_cons]
      constructor
      · rintro ⟨i, hi, c, hc, h⟩
        rcases c with c | w
        · simp [shc] at h
        · simp only [shc, Sum.inr.injEq, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by have := (ih.1 hc).1; omega, hi, (ih.1 hc).2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨j, h2, .inr v, ih.2 ⟨by omega, h3⟩, rfl⟩

private lemma inl_mem_clocks {ch : Tr → Finset ℕ} {n : ℕ} {t : Tr} {u : List ℕ} {k : ℕ}
    {b : Bool} : (.inl (u, k, b) : Clk) ∈ clocks ch n t ↔
      u.length < n ∧ IsV ch t (u ++ [k]) := by
  classical
  induction n generalizing t u with
  | zero => simp [clocks]
  | succ n ih =>
    simp only [clocks, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, dn, up,
      reduceCtorEq, false_or, Sum.inl.injEq, Prod.mk.injEq]
    cases u with
    | nil =>
      simp only [List.nil_append, IsV, and_true, List.length_nil, Nat.succ_pos, true_and]
      constructor
      · rintro ⟨i, hi, h | h | ⟨c, hc, h⟩⟩
        · exact h.1 ▸ hi
        · exact h.1 ▸ hi
        · rcases c with ⟨u, k, b⟩ | v <;> simp [shc] at h
      · intro h
        cases b
        · exact ⟨k, h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨k, h, Or.inl ⟨rfl, rfl⟩⟩
    | cons j u =>
      simp only [reduceCtorEq, false_and, false_or, List.cons_append, IsV, List.length_cons]
      constructor
      · rintro ⟨i, hi, c, hc, h⟩
        rcases c with ⟨u', k', b'⟩ | w
        · simp only [shc, Sum.inl.injEq, Prod.mk.injEq, List.cons.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
          exact ⟨by have := (ih.1 hc).1; omega, hi, (ih.1 hc).2⟩
        · simp [shc] at h
      · rintro ⟨h1, h2, h3⟩
        exact ⟨j, h2, .inl (u, k, b), ih.2 ⟨by omega, h3⟩, rfl⟩

/-! ### The generator of the contact process on a finite tree -/

/-- The generator of the contact process on the tree up to depth `n`. -/
private noncomputable def gen (ch : Tr → Finset ℕ) (lam : ℝ) (n : ℕ) (t : Tr) (f : St → ℝ)
    (s : St) : ℝ :=
  ∑ c ∈ clocks ch n t, rate lam c * (f (upd c s) - f s)

/-- The probability that the process started from the root reaches depth `n`. -/
private noncomputable def hitP (ch : Tr → Finset ℕ) (lam : ℝ) (n : ℕ) (t : Tr) : ℝ≥0∞ :=
  clockLaw (clocks ch n t) (⋃ N, Hit (fun j : clocks ch n t => rate lam j.1)
    (fun j : clocks ch n t => upd j.1) (tgtS {v | n ≤ v.length}) N ({[]}, {[]}))

private lemma Hit_mono_set {J σ : Type*} [DecidableEq J] {r : J → ℝ}
    {φ : J → σ → σ} {D D' : Set σ} (h : D ⊆ D') (N : ℕ) (a : σ) :
    Hit r φ D N a ⊆ Hit r φ D' N a := by
  induction N generalizing a with
  | zero => exact fun X hX => h hX
  | succ N ih =>
    rintro X (hX | ⟨j, h1, h2⟩)
    · exact Or.inl (h hX)
    · exact Or.inr ⟨j, h1, ih _ h2⟩

private lemma inr_of_inl {ch : Tr → Finset ℕ} {n : ℕ} {t : Tr} {e : EdgeIdx}
    (h : (.inl e : Clk) ∈ clocks ch n t) :
    (.inr (edst e) : Clk) ∈ clocks ch n t ∧ (.inr (esrc e) : Clk) ∈ clocks ch n t := by
  obtain ⟨u, k, b⟩ := e
  obtain ⟨h1, h2⟩ := inl_mem_clocks.1 h
  have h3 : (.inr (u ++ [k]) : Clk) ∈ clocks ch n t :=
    inr_mem_clocks.2 ⟨by simpa using h1, h2⟩
  have h4 : (.inr u : Clk) ∈ clocks ch n t :=
    inr_mem_clocks.2 ⟨h1.le, (IsV_snoc.1 h2).1⟩
  cases b <;> simp [edst, esrc, h3, h4]

private lemma upd_mem_clocks {ch : Tr → Finset ℕ} {n : ℕ} {t : Tr} {c : Clk}
    (hc : c ∈ clocks ch n t) {s : St} (hs : ∀ v ∈ s.1, (.inr v : Clk) ∈ clocks ch n t) :
    ∀ v ∈ (upd c s).1, (.inr v : Clk) ∈ clocks ch n t := by
  intro v hv
  rcases c with e | u
  · simp only [upd] at hv
    split_ifs at hv
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact (inr_of_inl hc).1
      · exact hs v hv
    · exact hs v hv
  · exact hs v (Finset.mem_of_mem_erase hv)

private instance instNonemptyClocks (ch : Tr → Finset ℕ) (n : ℕ) (t : Tr) :
    Nonempty (clocks ch n t) := ⟨⟨_, root_mem_clocks ch n t⟩⟩

/-- A nonnegative function on the states which is superharmonic as long as no vertex of `D` is
infected, and at least one when a vertex of `D` is infected, bounds the hitting probability. -/
private lemma hitP_le {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {t : Tr}
    {D : Set (List ℕ)} (hD : ∀ v : List ℕ, n ≤ v.length → v ∈ D) {h : St → ℝ}
    (h0 : ∀ s : St, (∀ v ∈ s.1, (.inr v : Clk) ∈ clocks ch n t) → 0 ≤ h s)
    (h1 : ∀ s : St, (∀ v ∈ s.1, (.inr v : Clk) ∈ clocks ch n t) → (∃ v ∈ s.1, v ∈ D) → 1 ≤ h s)
    (hsup : ∀ s : St, (∀ v ∈ s.1, (.inr v : Clk) ∈ clocks ch n t) → (∀ v ∈ s.1, v ∉ D) →
      gen ch lam n t h s ≤ 0) :
    hitP ch lam n t ≤ ENNReal.ofReal (h ({[]}, {[]})) := by
  have hsub : tgtS {v | n ≤ v.length} ⊆ tgtS D := by
    rintro s ⟨v, hv, hv'⟩
    exact ⟨v, hv, hD v hv'⟩
  refine (measure_mono (Set.iUnion_mono fun N => Hit_mono_set hsub N _)).trans ?_
  refine clockLaw_hit_le (fun j : clocks ch n t => rate_pos hlam j.1) (D := tgtS D)
    (I := {s : St | ∀ v ∈ s.1, (.inr v : Clk) ∈ clocks ch n t}) ?_ h0 h1 ?_ ?_
  · exact fun s hs _ j => upd_mem_clocks j.2 hs
  · intro s hs hsD
    have := hsup s hs fun v hv hvD => hsD ⟨v, hv, hvD⟩
    rwa [gen, ← Finset.sum_coe_sort] at this
  · simpa using root_mem_clocks ch n t

/-- The states of the process before depth `n` is reached: `s.1` is infected, `s.2` has been. -/
private def Inv (ch : Tr → Finset ℕ) (n : ℕ) (t : Tr) (s : St) : Prop :=
  s.1 ⊆ s.2 ∧ (∀ v ∈ s.2, IsV ch t v) ∧ (∀ v i, v ++ [i] ∈ s.2 → v ∈ s.2) ∧
    ∀ v ∈ s.2, v.length < n

private lemma Inv.upd {ch : Tr → Finset ℕ} {n : ℕ} {t : Tr} {s : St} (hs : Inv ch n t s)
    {c : Clk} (hc : c ∈ clocks ch n t) :
    upd c s ∈ tgtS {v | n ≤ v.length} ∨ Inv ch n t (upd c s) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  rcases c with ⟨u, k, b⟩ | u
  · by_cases he : esrc (u, k, b) ∈ s.1
    · have hupd : TargetedImmunisationThresholdWanted.upd (.inl (u, k, b)) s =
          (insert (edst (u, k, b)) s.1, insert (edst (u, k, b)) s.2) := by
        simp only [TargetedImmunisationThresholdWanted.upd, he, ite_true]
      rw [hupd]
      by_cases hl : n ≤ (edst (u, k, b)).length
      · exact Or.inl ⟨_, Finset.mem_insert_self _ _, hl⟩
      refine Or.inr ⟨Finset.insert_subset_insert _ h1, ?_, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact (inr_mem_clocks.1 (inr_of_inl hc).1).2
        · exact h2 v hv
      · intro v i hv
        rcases Finset.mem_insert.1 hv with h | hv
        · refine Finset.mem_insert_of_mem ?_
          cases b
          · simp only [esrc, edst, Bool.false_eq_true, ite_false] at he h
            exact h3 v i (h ▸ h3 _ _ (h1 he))
          · simp only [esrc, edst, ite_true] at he h
            have := (List.append_inj' h rfl).1
            exact this ▸ h1 he
        · exact Finset.mem_insert_of_mem (h3 v i hv)
      · intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact not_le.1 hl
        · exact h4 v hv
    · right
      simp only [TargetedImmunisationThresholdWanted.upd, he, ite_false]
      exact ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨(Finset.erase_subset _ _).trans h1, h2, h3, h4⟩

private lemma foldl_recover {F : Finset Clk} (l : List F) (hl : ∀ j ∈ l, ∃ v, j.1 = .inr v)
    (s : St) : ∀ v ∈ (l.foldl (fun b j => upd j.1 b) s).1, v ∈ s.1 ∧ ∀ j ∈ l, j.1 ≠ .inr v := by
  induction l generalizing s with
  | nil => simp
  | cons j l ih =>
    intro v hv
    obtain ⟨u, hu⟩ := hl j (by simp)
    obtain ⟨h1, h2⟩ := ih (fun j hj => hl j (by simp [hj])) _ v hv
    have h1' : v ∈ (upd j.1 s).1 := h1
    rw [hu] at h1'
    simp only [upd] at h1'
    refine ⟨Finset.mem_of_mem_erase h1', fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [hu]
      intro h
      exact (Finset.ne_of_mem_erase h1') (Sum.inr.inj h).symm
    · exact h2 i hi

/-- A nonnegative function which is superharmonic before depth `n` is reached, and at least one
when no vertex is infected, bounds the probability of extinction before depth `n`. -/
private lemma le_hitP {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 0 < n)
    {t : Tr} {g : St → ℝ} (h0 : ∀ s, 0 ≤ g s)
    (h1 : ∀ s, Inv ch n t s → [] ∈ s.2 → s.1 = ∅ → 1 ≤ g s)
    (hsup : ∀ s, Inv ch n t s → [] ∈ s.2 → gen ch lam n t g s ≤ 0) :
    ENNReal.ofReal (1 - g ({[]}, {[]})) ≤ hitP ch lam n t := by
  classical
  set D : Set St := tgtS {v | n ≤ v.length} with hDdef
  set I : Set St := {s | [] ∈ s.2 ∧ (∀ v ∈ s.1, (.inr v : Clk) ∈ clocks ch n t) ∧
    (s ∈ D ∨ Inv ch n t s)} with hIdef
  have hroot : ∀ (c : Clk) (s : St), [] ∈ s.2 → [] ∈ (upd c s).2 := by
    intro c s hs
    rcases c with e | v
    · simp only [upd]; split_ifs
      · exact Finset.mem_insert_of_mem hs
      · exact hs
    · exact hs
  let l : List (clocks ch n t) := (Finset.univ.filter fun j => ∃ v, j.1 = .inr v).toList
  refine le_clockLaw_hit (fun j : clocks ch n t => rate_pos hlam j.1) (D := D)
    (Z := {s | s.1 = ∅}) (I := I)
    ?_ (fun s _ => h0 s) ?_ ?_ l ?_ ?_
  · rintro s ⟨h2, h3, h4⟩ hsD j
    exact ⟨hroot _ _ h2, upd_mem_clocks j.2 h3, (h4.resolve_left hsD).upd j.2⟩
  · rintro s ⟨h2, h3, h4⟩ hsZ
    refine h1 s (h4.resolve_left ?_) h2 hsZ
    rintro ⟨v, hv, -⟩
    rw [show s.1 = ∅ from hsZ] at hv
    simp at hv
  · rintro s ⟨h2, h3, h4⟩ hsD -
    have := hsup s (h4.resolve_left hsD) h2
    rwa [gen, ← Finset.sum_coe_sort] at this
  · rintro s ⟨h2, h3, h4⟩
    right
    refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨h5, h6⟩ := foldl_recover l (by simp [l]) s v hv
    exact h6 ⟨_, h3 v h5⟩ (by simp [l]) rfl
  · refine ⟨by simp, by simpa using root_mem_clocks ch n t, Or.inr ⟨by simp, ?_, ?_, ?_⟩⟩
    · simp [IsV]
    · simp
    · simpa using hn

/-- The sum of `q` over the children and the parent of `v`. -/
private noncomputable def Nb (ch : Tr → Finset ℕ) (t : Tr) (q : List ℕ → ℝ) (v : List ℕ) : ℝ :=
  ∑ i ∈ ch (subAt v t), q (v ++ [i]) + if v = [] then 0 else q v.dropLast

private lemma Nb_nonneg {ch : Tr → Finset ℕ} {t : Tr} {q : List ℕ → ℝ} (hq : ∀ v, 0 ≤ q v)
    (v : List ℕ) : 0 ≤ Nb ch t q v := by
  unfold Nb
  have := Finset.sum_nonneg fun i (_ : i ∈ ch (subAt v t)) => hq (v ++ [i])
  split_ifs
  · simpa using this
  · exact add_nonneg this (hq _)

private lemma Nb_const_mul {ch : Tr → Finset ℕ} {t : Tr} {q : List ℕ → ℝ} (a : ℝ) (v : List ℕ) :
    Nb ch t (fun u => a * q u) v = a * Nb ch t q v := by
  unfold Nb
  rw [mul_add, Finset.mul_sum]
  split_ifs <;> simp

/-- A bound for the generator, vertex by vertex. -/
private lemma gen_le_sum {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {n : ℕ} {t : Tr}
    {f : St → ℝ} {s : St} (hs : ∀ v ∈ s.1, (.inr v : Clk) ∈ clocks ch n t) {R q : List ℕ → ℝ}
    (hq : ∀ v, 0 ≤ q v) (hR : ∀ v ∈ s.1, f (s.1.erase v, s.2) - f s ≤ -R v)
    (hA : ∀ e, esrc e ∈ s.1 → f (insert (edst e) s.1, insert (edst e) s.2) - f s ≤ q (edst e)) :
    gen ch lam n t f s ≤ ∑ v ∈ s.1, (lam * Nb ch t q v - R v) := by
  classical
  set S := clocks ch n t with hS
  have hsplit : gen ch lam n t f s = ∑ e ∈ S.toLeft, lam * (f (upd (.inl e) s) - f s) +
      ∑ v ∈ S.toRight, (f (upd (.inr v) s) - f s) := by
    rw [gen, ← hS, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
    simp [rate]
  have hinr : ∑ v ∈ S.toRight, (f (upd (.inr v) s) - f s) ≤ ∑ v ∈ s.1, -R v := by
    have hsub : s.1 ⊆ S.toRight := fun v hv => Finset.mem_toRight.2 (hs v hv)
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_le_sum fun v hv => hR v hv
    · intro v _ hv
      simp [upd, Finset.erase_eq_of_notMem hv]
  have hinl : ∑ e ∈ S.toLeft, lam * (f (upd (.inl e) s) - f s) ≤
      ∑ v ∈ s.1, lam * Nb ch t q v := by
    have h1 : ∑ e ∈ S.toLeft, lam * (f (upd (.inl e) s) - f s) ≤
        ∑ e ∈ S.toLeft with esrc e ∈ s.1, lam * q (edst e) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases he : esrc e ∈ s.1
      · simp only [upd, he, ite_true]
        exact mul_le_mul_of_nonneg_left (hA e he) hlam
      · simp [upd, he]
    refine h1.trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := esrc) (t := s.1)
      (fun e he => (Finset.mem_filter.1 he).2)]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hlam
    let P : Finset EdgeIdx := if v = [] then ∅ else {(v.dropLast, v.getLastD 0, false)}
    have hsub : ({e ∈ S.toLeft.filter fun e => esrc e ∈ s.1 | esrc e = v}) ⊆
        (ch (subAt v t)).image (fun i => ((v, i, true) : EdgeIdx)) ∪ P := by
      rintro ⟨u, k, b⟩ he
      simp only [Finset.mem_filter, Finset.mem_toLeft] at he
      obtain ⟨⟨h2, -⟩, h3⟩ := he
      have h4 := (inl_mem_clocks.1 h2).2
      cases b
      · simp only [esrc, Bool.false_eq_true, ite_false] at h3
        refine Finset.mem_union_right _ ?_
        simp only [P, ← h3]
        simp
      · simp only [esrc, ite_true] at h3
        subst h3
        exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, (IsV_snoc.1 h4).2, rfl⟩)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hq _).trans ?_
    refine (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hq (edst e))).trans
      ((Finset.sum_union_inter (f := fun e => q (edst e))).le.trans ?_)
    unfold Nb
    refine add_le_add (le_of_eq ?_) ?_
    · rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      simp [edst]
    · by_cases hv : v = []
      · simp [P, hv]
      · simp [P, hv, edst]
  rw [hsplit]
  refine (add_le_add hinl hinr).trans (le_of_eq ?_)
  rw [← Finset.sum_add_distrib]
  rfl

/-! ### Drift of potentials and of clusters of stars -/

/-- The drift of a linear potential. -/
private lemma gen_sum_le {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {n : ℕ} {t : Tr} {s : St}
    (hs : ∀ v ∈ s.1, (.inr v : Clk) ∈ clocks ch n t) {y : List ℕ → ℝ} (hy : ∀ v, 0 ≤ y v) :
    gen ch lam n t (fun s => ∑ v ∈ s.1, y v) s ≤ ∑ v ∈ s.1, (lam * Nb ch t y v - y v) := by
  refine gen_le_sum hlam hs hy (fun v hv => ?_) fun e _ => ?_
  · simp only
    rw [← Finset.add_sum_erase _ _ hv]; linarith
  · simp only
    by_cases h : edst e ∈ s.1
    · rw [Finset.insert_eq_of_mem h, sub_self]; exact hy _
    · rw [Finset.sum_insert h]; linarith

/-- The size `M` of the potential of a cluster of at most `k` stars. -/
private noncomputable def bigM (k : ℕ) (P Γ : ℝ) : ℝ :=
  Real.exp (2 * k * (P + Γ)) * (P + 2) ^ k * (P + Γ)

open Classical in
/-- The potential of a cluster `S` of stars, with weights `ζ` on the other vertices. -/
private noncomputable def clus (S : List ℕ → Prop) (ζ : List ℕ → ℝ) (k : ℕ) (P Γ : ℝ)
    (s : St) : ℝ :=
  bigM k P Γ * (1 - Real.exp (-(∑ v ∈ s.1, ζ v + Real.log (P + 2) * (s.1.filter S).card))) +
    ∑ v ∈ s.1, ζ v

private lemma bigM_nonneg {k : ℕ} {P Γ : ℝ} (hP : 0 ≤ P) (hΓ : 0 ≤ Γ) : 0 ≤ bigM k P Γ := by
  unfold bigM; positivity

private lemma clus_nonneg {S : List ℕ → Prop} {ζ : List ℕ → ℝ} (hζ : ∀ v, 0 ≤ ζ v) {k : ℕ}
    {P Γ : ℝ} (hP : 0 ≤ P) (hΓ : 0 ≤ Γ) (s : St) : 0 ≤ clus S ζ k P Γ s := by
  classical
  have h1 : 0 ≤ ∑ v ∈ s.1, ζ v := Finset.sum_nonneg fun v _ => hζ v
  have h2 : 0 ≤ Real.log (P + 2) := Real.log_nonneg (by linarith)
  have h3 : Real.exp (-(∑ v ∈ s.1, ζ v + Real.log (P + 2) * (s.1.filter S).card)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ Real.log (P + 2) * (s.1.filter S).card := by positivity
    linarith
  exact add_nonneg (mul_nonneg (bigM_nonneg hP hΓ) (by linarith)) h1

open Classical in
/-- **Drift of a cluster of stars.** -/
private lemma gen_clus_le {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {n : ℕ} {t : Tr}
    {s : St} (hs : ∀ v ∈ s.1, (.inr v : Clk) ∈ clocks ch n t) {S : List ℕ → Prop}
    {ζ e : List ℕ → ℝ} (hζ : ∀ v, 0 ≤ ζ v) (hζS : ∀ v, S v → ζ v = 0) (he : ∀ v, 0 ≤ e v)
    {k : ℕ} {P Γ : ℝ} (hP : 0 ≤ P) (hΓ : 0 ≤ Γ) (hk : (s.1.filter S).card ≤ k)
    (hS : ∀ v ∈ s.1, S v → lam * Nb ch t (fun u => if S u then 1 else ζ u) v ≤ P)
    (hN : ∀ v ∈ s.1, ¬ S v → lam * Nb ch t (fun u => if S u then 1 else ζ u) v ≤ ζ v / 2 + e v) :
    gen ch lam n t (clus S ζ k P Γ) s ≤ -Γ * (s.1.filter S).card +
      (bigM k P Γ + 1) * ∑ v ∈ s.1 with ¬ S v, e v := by
  set zb : List ℕ → ℝ := fun u => if S u then 1 else ζ u with hzb
  set w := Real.log (P + 2) with hw
  set M := bigM k P Γ with hM
  set Z := ∑ v ∈ s.1, ζ v with hZ
  set c : ℕ := (s.1.filter S).card with hc
  set m := M * Real.exp (-(Z + w * c)) with hm
  have hM0 : 0 ≤ M := bigM_nonneg hP hΓ
  have hew : Real.exp w = P + 2 := Real.exp_log (by linarith)
  have hw0 : 0 ≤ w := Real.log_nonneg (by linarith)
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun v _ => hζ v
  have hm0 : 0 ≤ m := mul_nonneg hM0 (Real.exp_pos _).le
  have hmM : m ≤ M := by
    refine mul_le_of_le_one_right hM0 ?_
    rw [Real.exp_le_one_iff]
    have : 0 ≤ w * c := by positivity
    linarith
  have hzb0 : ∀ u, 0 ≤ zb u := by
    intro u; simp only [hzb]; split_ifs
    · norm_num
    · exact hζ u
  have hval : clus S ζ k P Γ s = M - m + Z := by
    simp only [clus, ← hM, ← hw, ← hZ, ← hc, hm]; ring
  have key := gen_le_sum hlam hs (f := clus S ζ k P Γ) (q := fun u => (m + 1) * zb u)
    (R := fun v => if S v then m * (P + 1) else (m + 1) * ζ v)
    (fun v => mul_nonneg (by linarith) (hzb0 v)) ?_ ?_
  · refine key.trans ?_
    have hle : ∀ v ∈ s.1, lam * Nb ch t (fun u => (m + 1) * zb u) v -
        (if S v then m * (P + 1) else (m + 1) * ζ v) ≤
        (if S v then P - m else 0) + (if ¬ S v then (-(ζ v / 2) + (M + 1) * e v) else 0) := by
      intro v hv
      rw [Nb_const_mul]
      by_cases hSv : S v
      · simp only [hSv, ite_true, not_true, ite_false, add_zero]
        nlinarith [hS v hv hSv]
      · simp only [hSv, ite_false, not_false_iff, ite_true, zero_add]
        have h1 := hN v hv hSv
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ m + 1)
        have h3 := mul_le_mul_of_nonneg_right hmM (he v)
        nlinarith [mul_nonneg hm0 (hζ v), he v]
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, ← hc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hZ' : ∑ v ∈ s.1 with ¬ S v, -(ζ v / 2) = -(Z / 2) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, hZ, Finset.sum_filter]
      congr 2
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hSv : S v <;> simp [hSv, hζS]
    rw [hZ']
    have hmain : (c : ℝ) * (P - m) - Z / 2 ≤ -Γ * c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0]; simp; linarith
      have hck : (c : ℝ) ≤ k := by exact_mod_cast hk
      have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast h0
      by_cases hbig : 2 * k * (P + Γ) ≤ Z
      · nlinarith [mul_le_mul_of_nonneg_right hck (by linarith : 0 ≤ P + Γ),
          mul_nonneg (by linarith : (0 : ℝ) ≤ c) hm0]
      · have hm1 : P + Γ ≤ m := by
          have h1 : Real.exp (-(2 * k * (P + Γ) + w * k)) ≤ Real.exp (-(Z + w * c)) := by
            refine Real.exp_le_exp.2 (neg_le_neg (add_le_add (not_le.1 hbig).le ?_))
            exact mul_le_mul_of_nonneg_left hck hw0
          have h2 : M * Real.exp (-(2 * k * (P + Γ) + w * k)) = P + Γ := by
            have h3 : Real.exp (w * k) = (P + 2) ^ k := by
              rw [mul_comm, Real.exp_nat_mul, hew]
            rw [hM, bigM, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, h3]
            have := (Real.exp_pos (2 * k * (P + Γ))).ne'
            have : (P + 2) ^ k ≠ 0 := by positivity
            field_simp
          calc P + Γ = M * Real.exp (-(2 * k * (P + Γ) + w * k)) := h2.symm
            _ ≤ m := mul_le_mul_of_nonneg_left h1 hM0
        nlinarith
    linarith
  · intro v hv
    have hsum : ∑ u ∈ s.1.erase v, ζ u = Z - ζ v := by
      rw [hZ, ← Finset.add_sum_erase _ _ hv]; ring
    by_cases hSv : S v
    · have hcard : ((s.1.erase v).filter S).card = c - 1 := by
        rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hv, hSv⟩)]
      have hc1 : 1 ≤ c := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, hSv⟩⟩
      have hE : Real.exp (-(Z + w * ((c - 1 : ℕ) : ℝ))) = Real.exp (-(Z + w * c)) * (P + 2) := by
        rw [← hew, ← Real.exp_add, Nat.cast_sub hc1]; congr 1; push_cast; ring
      have hnew : clus S ζ k P Γ (s.1.erase v, s.2) = M - m * (P + 2) + Z := by
        simp only [clus, hsum, hcard, hζS v hSv, sub_zero, ← hM, ← hw, hE, hm]; ring
      rw [hnew, hval]
      simp only [hSv, ite_true]
      linarith
    · have hcard : ((s.1.erase v).filter S).card = c := by
        rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [hSv])]
      have hE : Real.exp (-(Z - ζ v + w * c)) = Real.exp (-(Z + w * c)) * Real.exp (ζ v) := by
        rw [← Real.exp_add]; congr 1; ring
      have hnew : clus S ζ k P Γ (s.1.erase v, s.2) = M - m * Real.exp (ζ v) + (Z - ζ v) := by
        simp only [clus, hsum, hcard, ← hM, ← hw, hE, hm]; ring
      rw [hnew, hval]
      simp only [hSv, ite_false]
      nlinarith [Real.add_one_le_exp (ζ v)]
  · intro e' _
    set u := edst e'
    by_cases hu : u ∈ s.1
    · rw [Finset.insert_eq_of_mem hu]
      have : clus S ζ k P Γ (s.1, insert u s.2) = clus S ζ k P Γ s := rfl
      rw [this, sub_self]
      exact mul_nonneg (by linarith) (hzb0 u)
    have hsum : ∑ x ∈ insert u s.1, ζ x = Z + ζ u := by
      rw [Finset.sum_insert hu, add_comm]
    by_cases hSu : S u
    · have hcard : ((insert u s.1).filter S).card = c + 1 := by
        rw [Finset.filter_insert, ite_eq_left hSu, Finset.card_insert_of_notMem (by simp [hu])]
      have hnew : clus S ζ k P Γ (insert u s.1, insert u s.2) =
          M - m * Real.exp (-w) + Z := by
        have hE : Real.exp (-(Z + w * ((c + 1 : ℕ) : ℝ))) =
            Real.exp (-(Z + w * c)) * Real.exp (-w) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        simp only [clus, hsum, hcard, hζS u hSu, add_zero, ← hM, ← hw, hE, hm]; ring
      rw [hnew, hval]
      simp only [hzb, hSu, ite_true]
      nlinarith [Real.exp_pos (-w), mul_nonneg hm0 (Real.exp_pos (-w)).le]
    · have hcard : ((insert u s.1).filter S).card = c := by
        rw [Finset.filter_insert, ite_eq_right hSu]
      have hnew : clus S ζ k P Γ (insert u s.1, insert u s.2) =
          M - m * Real.exp (-ζ u) + (Z + ζ u) := by
        have hE : Real.exp (-(Z + ζ u + w * c)) =
            Real.exp (-(Z + w * c)) * Real.exp (-ζ u) := by
          rw [← Real.exp_add]; congr 1; ring
        simp only [clus, hsum, hcard, ← hM, ← hw, hE, hm]; ring
      rw [hnew, hval]
      simp only [hzb, hSu, ite_false]
      nlinarith [Real.add_one_le_exp (-ζ u)]

/-- Auxiliary recursion for `pot`: `p` is the current vertex and `c` its potential. -/
private def potAux (W : List ℕ → ℝ) (κ : List ℕ → List ℕ → ℝ → ℝ) :
    List ℕ → ℝ → List ℕ → ℝ
  | _, c, [] => c
  | p, c, i :: v => potAux W κ (p ++ [i]) (W (p ++ [i]) + κ p (p ++ [i]) c) v

/-- The potential with value `W []` at the root, and value `W (v ++ [i]) + κ v (v ++ [i]) y` at
the child `v ++ [i]` of a vertex `v` with value `y`. -/
private def pot (W : List ℕ → ℝ) (κ : List ℕ → List ℕ → ℝ → ℝ) (v : List ℕ) : ℝ :=
  potAux W κ [] (W []) v

private lemma pot_nil (W : List ℕ → ℝ) (κ : List ℕ → List ℕ → ℝ → ℝ) : pot W κ [] = W [] := rfl

private lemma pot_snoc (W : List ℕ → ℝ) (κ : List ℕ → List ℕ → ℝ → ℝ) (v : List ℕ) (i : ℕ) :
    pot W κ (v ++ [i]) = W (v ++ [i]) + κ v (v ++ [i]) (pot W κ v) := by
  have : ∀ (p : List ℕ) (c : ℝ), potAux W κ p c (v ++ [i]) =
      W (p ++ v ++ [i]) + κ (p ++ v) (p ++ v ++ [i]) (potAux W κ p c v) := by
    induction v with
    | nil => intro p c; simp [potAux]
    | cons j v ih => intro p c; simp [potAux, ih]
  simpa [pot] using this [] (W [])

private lemma pot_nonneg {W : List ℕ → ℝ} {κ : List ℕ → List ℕ → ℝ → ℝ} (hW : ∀ v, 0 ≤ W v)
    (hκ : ∀ u v y, 0 ≤ y → 0 ≤ κ u v y) (v : List ℕ) : 0 ≤ pot W κ v := by
  induction v using List.reverseRecOn with
  | nil => exact hW _
  | append_singleton v i ih => rw [pot_snoc]; exact add_nonneg (hW _) (hκ _ _ _ ih)

private lemma le_pot {W : List ℕ → ℝ} {κ : List ℕ → List ℕ → ℝ → ℝ} (hW : ∀ v, 0 ≤ W v)
    (hκ : ∀ u v y, 0 ≤ y → 0 ≤ κ u v y) (v : List ℕ) : W v ≤ pot W κ v := by
  induction v using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton v i _ =>
    rw [pot_snoc]; linarith [hκ v (v ++ [i]) _ (pot_nonneg hW hκ v)]

/-! ### Upper bound without stars -/

/-- The value of the family `V` at the subtree of `v`, with the depth that remains. -/
private def atV {β : Type*} (V : ℕ → Tr → β) (n : ℕ) (t : Tr) (v : List ℕ) : β :=
  V (n - v.length) (subAt v t)

private lemma atV_snoc {β : Type*} (V : ℕ → Tr → β) {n : ℕ} (t : Tr) (v : List ℕ) (i : ℕ) :
    atV V n t (v ++ [i]) = V (n - v.length - 1) (sub i (subAt v t)) := by
  simp only [atV, subAt_snoc, List.length_append, List.length_singleton]
  rw [Nat.sub_sub]

private lemma atV_eq {β : Type*} (V : ℕ → Tr → β) {n : ℕ} (t : Tr) {v : List ℕ}
    (hv : v.length < n) : atV V n t v = V (n - v.length - 1 + 1) (subAt v t) := by
  simp only [atV]; congr 1; omega

/-- The potential of the vertices at depth `n` and of the vertices with more than `K` children. -/
private noncomputable def VI (ch : Tr → Finset ℕ) (K : ℕ) (c : ℝ) : ℕ → Tr → ℝ
  | 0, _ => 1
  | n + 1, t => if K < (ch t).card then 1 else c * ∑ i ∈ ch t, VI ch K c n (sub i t)

private lemma VI_nonneg {ch : Tr → Finset ℕ} {K : ℕ} {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (t : Tr) :
    0 ≤ VI ch K c n t := by
  induction n generalizing t with
  | zero => simp [VI]
  | succ n ih =>
    simp only [VI]; split_ifs
    · exact zero_le_one
    · exact mul_nonneg hc (Finset.sum_nonneg fun i _ => ih _)

private lemma hitP_le_VI {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 < lam) {K : ℕ} {c : ℝ}
    (hc : 0 < c) (hcK : lam ≤ c * (1 - c * lam * K)) (n : ℕ) (t : Tr) :
    hitP ch lam n t ≤ ENNReal.ofReal (VI ch K c n t) := by
  set W : List ℕ → ℝ := atV (VI ch K c) n t with hW
  set y : List ℕ → ℝ := pot W (fun _ _ y => c * y) with hy
  have hW0 : ∀ v, 0 ≤ W v := fun v => VI_nonneg hc.le _ _
  have hκ : ∀ (_ _ : List ℕ) (y : ℝ), 0 ≤ y → 0 ≤ c * y := fun _ _ y h => mul_nonneg hc.le h
  have hy0 : ∀ v, 0 ≤ y v := pot_nonneg hW0 hκ
  have hWy : ∀ v, W v ≤ y v := le_pot hW0 hκ
  have hinit : ∑ v ∈ ({[]} : Finset (List ℕ)), y v = VI ch K c n t := by
    simp [hy, pot_nil, hW, atV]
  have := hitP_le hlam (ch := ch) (n := n) (t := t)
    (D := {v | n ≤ v.length ∨ K < (ch (subAt v t)).card}) (fun v hv => Or.inl hv)
    (h := fun s => ∑ v ∈ s.1, y v) (fun s _ => Finset.sum_nonneg fun v _ => hy0 v) ?_ ?_
  · rwa [hinit] at this
  · rintro s - ⟨v, hv, hvD⟩
    have h1 : 1 ≤ W v := by
      simp only [hW, atV]
      rcases hvD with h | h
      · rw [Nat.sub_eq_zero_of_le h]; simp [VI]
      · rcases Nat.eq_zero_or_pos (n - v.length) with h0 | h0
        · rw [h0]; simp [VI]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
          rw [hm]; simp [VI, h]
    exact (h1.trans (hWy v)).trans (Finset.single_le_sum (fun v _ => hy0 v) hv)
  · intro s hs hsD
    refine (gen_sum_le hlam.le hs hy0).trans (Finset.sum_nonpos fun v hv => ?_)
    have hvD := hsD v hv
    simp only [Set.mem_ofPred_eq, not_or, not_le, not_lt] at hvD
    obtain ⟨hvn, hvK⟩ := hvD
    have hWv : W v = c * ∑ i ∈ ch (subAt v t), W (v ++ [i]) := by
      simp only [hW, atV_snoc]
      rw [atV_eq _ _ hvn]
      simp only [VI, not_lt.2 hvK, ite_false]
    have hsum : ∑ i ∈ ch (subAt v t), y (v ++ [i]) =
        ∑ i ∈ ch (subAt v t), W (v ++ [i]) + (ch (subAt v t)).card * (c * y v) := by
      simp only [hy, pot_snoc, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((ch (subAt v t)).card : ℝ) ≤ K := by exact_mod_cast hvK
    have hpar : c * (if v = [] then 0 else y v.dropLast) = y v - W v := by
      rcases List.eq_nil_or_concat v with rfl | ⟨u, i, rfl⟩
      · simp [hy, pot_nil]
      · simp [hy, pot_snoc]
    have hkey : c * (lam * Nb ch t y v) ≤ c * y v := by
      have h1 : c * (lam * Nb ch t y v) = lam * W v +
          lam * c * c * ((ch (subAt v t)).card * y v) + lam * (y v - W v) := by
        rw [Nb, hsum]; linear_combination lam * hpar - lam * hWv
      have h2 := mul_le_mul_of_nonneg_right hcard (hy0 v)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ lam * c * c)
      have h4 := mul_le_mul_of_nonneg_right hcK (hy0 v)
      rw [h1]
      nlinarith
    linarith [le_of_mul_le_mul_left hkey hc]

/-! ### Upper bound with isolated stars -/

/-- The root is a star: it has more than `s0` children. -/
private def isStar (ch : Tr → Finset ℕ) (s0 : ℕ) (t : Tr) : Prop := s0 < (ch t).card

open Classical in
/-- The number of children of the root which are stars. -/
private noncomputable def nStar (ch : Tr → Finset ℕ) (s0 : ℕ) (t : Tr) : ℕ :=
  ((ch t).filter fun i => isStar ch s0 (sub i t)).card

/-- The root has more than `Kc` children, or more than `Ns` children which are stars. -/
private def badT (ch : Tr → Finset ℕ) (s0 Kc Ns : ℕ) (t : Tr) : Prop :=
  Kc < (ch t).card ∨ Ns < nStar ch s0 t

open Classical in
/-- The potential of the vertices at depth `n` and of the bad vertices. -/
private noncomputable def VII (ch : Tr → Finset ℕ) (s0 Kc Ns : ℕ) (L : ℝ) : ℕ → Tr → ℝ
  | 0, _ => 1
  | n + 1, t => if badT ch s0 Kc Ns t then 1 else L * ∑ i ∈ ch t, VII ch s0 Kc Ns L n (sub i t)

private lemma VII_nonneg {ch : Tr → Finset ℕ} {s0 Kc Ns : ℕ} {L : ℝ} (hL : 0 ≤ L) (n : ℕ)
    (t : Tr) : 0 ≤ VII ch s0 Kc Ns L n t := by
  induction n generalizing t with
  | zero => simp [VII]
  | succ n ih =>
    simp only [VII]; split_ifs
    · exact zero_le_one
    · exact mul_nonneg hL (Finset.sum_nonneg fun i _ => ih _)

private lemma gen_add (ch : Tr → Finset ℕ) (lam : ℝ) (n : ℕ) (t : Tr) (f g : St → ℝ) (s : St) :
    gen ch lam n t (fun s => f s + g s) s = gen ch lam n t f s + gen ch lam n t g s := by
  simp only [gen, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

private lemma gen_sum_mul {ι : Type*} (ch : Tr → Finset ℕ) (lam : ℝ) (n : ℕ) (t : Tr)
    (U : Finset ι) (a : ι → ℝ) (f : ι → St → ℝ) (s : St) :
    gen ch lam n t (fun s => ∑ u ∈ U, a u * f u s) s = ∑ u ∈ U, a u * gen ch lam n t (f u) s := by
  simp only [gen, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

open Classical in
/-- The weight `4 * lam` on non-star children `v` of `u` (and `0` elsewhere), where `S` marks the
stars. -/
private noncomputable def zetaII (S : List ℕ → Prop) (lam : ℝ) (u v : List ℕ) : ℝ :=
  if v ≠ [] ∧ v.dropLast = u ∧ ¬ S v then 4 * lam else 0

open Classical in
/-- The cost at the vertex `v` for the star `u`. -/
private noncomputable def costII (ch : Tr → Finset ℕ) (t : Tr) (S : List ℕ → Prop) (lam : ℝ)
    (u v : List ℕ) : ℝ :=
  lam * ∑ i ∈ ch (subAt v t), (if v ++ [i] = u then 1 else 0) +
    if v = [] then 0 else (if v.dropLast = u then (if S v then lam else 0) else 0) +
      lam * zetaII S lam u v.dropLast

open Classical in
/-- The total cost at the vertex `v` over all stars. -/
private noncomputable def totII (ch : Tr → Finset ℕ) (t : Tr) (S : List ℕ → Prop) (lam : ℝ)
    (y : List ℕ → ℝ) (v : List ℕ) : ℝ :=
  lam * ∑ i ∈ ch (subAt v t), (if S (v ++ [i]) then y (v ++ [i]) else 0) +
    if v = [] then 0 else (if S v ∧ S v.dropLast then lam * y v.dropLast else 0) +
      if v.dropLast ≠ [] ∧ ¬ S v.dropLast ∧ S v.dropLast.dropLast then
        4 * lam ^ 2 * y v.dropLast.dropLast else 0

private lemma zetaII_nonneg {S : List ℕ → Prop} {lam : ℝ} (h : 0 ≤ lam) (u v : List ℕ) :
    0 ≤ zetaII S lam u v := by
  unfold zetaII; split_ifs <;> linarith

private lemma costII_nonneg {ch : Tr → Finset ℕ} {t : Tr} {S : List ℕ → Prop} {lam : ℝ}
    (h : 0 ≤ lam) (u v : List ℕ) : 0 ≤ costII ch t S lam u v := by
  classical
  unfold costII
  have h1 : 0 ≤ lam * ∑ i ∈ ch (subAt v t), (if v ++ [i] = u then (1 : ℝ) else 0) :=
    mul_nonneg h (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)
  have h2 := mul_nonneg h (zetaII_nonneg (S := S) h u v.dropLast)
  split_ifs <;> linarith

/-- Summing the costs over the stars. -/
private lemma sum_costII_le {ch : Tr → Finset ℕ} {t : Tr} {S : List ℕ → Prop} {lam : ℝ}
    (h : 0 ≤ lam) {y : List ℕ → ℝ} (hy : ∀ v, 0 ≤ y v) {U : Finset (List ℕ)}
    (hU : ∀ u ∈ U, S u) (v : List ℕ) :
    ∑ u ∈ U, y u * costII ch t S lam u v ≤ totII ch t S lam y v := by
  classical
  have hpick : ∀ (x : List ℕ) (a : ℝ), 0 ≤ a →
      ∑ u ∈ U, y u * (if x = u then a else 0) ≤ if S x then a * y x else 0 := by
    intro x a ha
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
    split_ifs with h1 h2 h2
    · rw [mul_comm]
    · exact absurd (hU x h1) h2
    · exact mul_nonneg ha (hy x)
    · exact le_rfl
  unfold costII totII
  simp only [mul_add, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · have : ∑ u ∈ U, y u * (lam * ∑ i ∈ ch (subAt v t), (if v ++ [i] = u then (1 : ℝ) else 0)) =
        lam * ∑ i ∈ ch (subAt v t), ∑ u ∈ U, y u * (if v ++ [i] = u then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) h
    simpa using hpick (v ++ [i]) 1 zero_le_one
  · by_cases hv : v = []
    · simp [hv]
    · simp only [hv, ite_false, mul_add, Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · by_cases hSv : S v
        · simpa [hSv] using hpick v.dropLast lam h
        · simp [hSv]
      · by_cases h1 : v.dropLast ≠ [] ∧ ¬ S v.dropLast
        · have := hpick v.dropLast.dropLast (4 * lam ^ 2) (by positivity)
          simp only [h1, ne_eq, not_false_iff, true_and]
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) this
          simp only [zetaII, h1, ne_eq, not_false_iff, true_and, and_true]
          split_ifs <;> ring
        · have h2 : ¬ (v.dropLast ≠ [] ∧ ¬ S v.dropLast ∧ S v.dropLast.dropLast) :=
            fun h3 => h1 ⟨h3.1, h3.2.1⟩
          rw [ite_eq_right h2]
          refine le_of_eq (Finset.sum_eq_zero fun u _ => ?_)
          have h4 : ¬ (v.dropLast ≠ [] ∧ v.dropLast.dropLast = u ∧ ¬ S v.dropLast) :=
            fun h3 => h1 ⟨h3.1, h3.2.2⟩
          simp [zetaII, h4]

private lemma zb_sum_le {ch : Tr → Finset ℕ} {t : Tr} {S : List ℕ → Prop} {lam : ℝ}
    (h : 0 ≤ lam) {u v : List ℕ} (huv : ¬ v = u) :
    lam * Nb ch t (fun x => open Classical in if x = u then 1 else zetaII S lam u x) v ≤
      zetaII S lam u v / 2 + costII ch t S lam u v := by
  classical
  have h1 : ∀ i, (if v ++ [i] = u then (1 : ℝ) else zetaII S lam u (v ++ [i])) =
      if v ++ [i] = u then 1 else 0 := by
    intro i
    have : zetaII S lam u (v ++ [i]) = 0 := by simp [zetaII, huv]
    rw [this]
  have h2 := zetaII_nonneg (S := S) h u v
  unfold Nb costII
  simp only [h1]
  rw [mul_add]
  by_cases hv : v = []
  · simp only [hv, ite_true, mul_zero, add_zero]
    rw [hv] at h2
    linarith
  · simp only [hv, ite_false]
    by_cases hp : v.dropLast = u
    · simp only [hp, ite_true]
      have h3 := zetaII_nonneg (S := S) h u u
      by_cases hSv : S v
      · simp only [hSv, ite_true]; nlinarith [mul_nonneg h h3]
      · have : zetaII S lam u v = 4 * lam := by simp [zetaII, hv, hp, hSv]
        rw [this]
        simp only [hSv, ite_false]; nlinarith [mul_nonneg h h3]
    · simp only [hp, ite_false]; linarith

open Classical in
/-- The contribution of the parent to the drift at one vertex, for isolated stars. -/
private lemma drift_II_parent {S : List ℕ → Prop} {lam L B : ℝ} (hlam : 0 < lam) (hB : 1 ≤ B)
    (hL : L = 8 * lam * B) {W y : List ℕ → ℝ} (hW : ∀ v, 0 ≤ W v) (hy0 : ∀ v, 0 ≤ y v)
    (hsn : ∀ (u : List ℕ) (i : ℕ), y (u ++ [i]) = W (u ++ [i]) +
      (if S u ∧ ¬ S (u ++ [i]) then lam else L) * y u) (v : List ℕ) :
    lam * (if v = [] then 0 else if S v.dropLast then 0 else y v.dropLast) +
      B * (if v = [] then 0 else (if S v ∧ S v.dropLast then lam * y v.dropLast else 0) +
        if v.dropLast ≠ [] ∧ ¬ S v.dropLast ∧ S v.dropLast.dropLast then
          4 * lam ^ 2 * y v.dropLast.dropLast else 0) ≤ 5 / 8 * y v := by
  have hLlam : lam ≤ L := by rw [hL]; nlinarith
  have hL0 : 0 < L := hlam.trans_le hLlam
  have hyv := hy0 v
  rcases List.eq_nil_or_concat' v with hv | ⟨u, i, hv⟩
  · simp only [hv, ite_true, mul_zero, add_zero]
    rw [hv] at hyv; linarith
  · replace hv : v = u ++ [i] := by simpa using hv
    have hne : v ≠ [] := by rw [hv]; simp
    have hd : v.dropLast = u := by rw [hv]; simp
    have hyu := hy0 u
    have hv' := hsn u i
    rw [← hv] at hv'
    have hWv0 := hW v
    simp only [hne, ite_false, hd]
    by_cases hSu : S u
    · simp only [hSu, ite_true, not_true, false_and, and_false, ite_false, mul_zero, zero_add,
        and_true, add_zero]
      by_cases hSv : S v
      · simp only [hSv, ite_true]
        simp only [hSv, not_true, and_false, ite_false] at hv'
        have : B * (lam * y u) = L * y u / 8 := by rw [hL]; ring
        rw [this]; linarith
      · simp only [hSv, ite_false, mul_zero]; linarith
    · simp only [hSu, ite_false, and_false, not_false_iff, true_and, zero_add]
      simp only [hSu, false_and, ite_false] at hv'
      have h3 : lam * y u ≤ y v / 8 := by
        have : lam * y u ≤ L * y u / 8 := by
          rw [hL]; nlinarith [mul_nonneg hlam.le hyu]
        linarith
      by_cases h4 : u ≠ [] ∧ S u.dropLast
      · rw [ite_eq_left h4]
        obtain ⟨w, j, hw⟩ := (List.eq_nil_or_concat' u).resolve_left h4.1
        replace hw : u = w ++ [j] := by simpa using hw
        have hdw : u.dropLast = w := by rw [hw]; simp
        have hyw := hy0 w
        have hu' := hsn w j
        rw [← hw] at hu'
        have hSw : S w := hdw ▸ h4.2
        simp only [hSw, hSu, not_false_iff, and_true, ite_true] at hu'
        have h5 : lam * y w ≤ y u := by have := hW u; linarith
        have h6 : L * (lam * y w) ≤ L * y u := mul_le_mul_of_nonneg_left h5 hL0.le
        have h7 : B * (4 * lam ^ 2 * y w) = L * (lam * y w) / 2 := by rw [hL]; ring
        rw [hdw, h7]
        linarith
      · rw [ite_eq_right h4]; linarith

open Classical in
/-- The contribution of the children to the drift at one vertex, for isolated stars. -/
private lemma drift_II_children {S : List ℕ → Prop} {lam L B : ℝ} {s0 Kc Ns : ℕ}
    (hlam : 0 < lam) (hB : 1 ≤ B) (hL : L = 8 * lam * B)
    (hs0 : L ^ 2 * s0 ≤ 1) (hNs : L ^ 2 * Ns ≤ 1) {W y : List ℕ → ℝ} (hW : ∀ v, 0 ≤ W v)
    (hy0 : ∀ v, 0 ≤ y v) (hsn : ∀ (u : List ℕ) (i : ℕ), y (u ++ [i]) = W (u ++ [i]) +
      (if S u ∧ ¬ S (u ++ [i]) then lam else L) * y u) {v : List ℕ} (hWy : W v ≤ y v)
    {C : Finset ℕ} (hWv : W v = L * ∑ i ∈ C, W (v ++ [i])) (h0 : ¬ S v → C.card ≤ s0)
    (h1 : C.card ≤ Kc) (h2 : S v → (C.filter fun i => S (v ++ [i])).card ≤ Ns) :
    lam * ∑ i ∈ C, (if S (v ++ [i]) then 0 else y (v ++ [i])) +
      B * (lam * ∑ i ∈ C, (if S (v ++ [i]) then y (v ++ [i]) else 0)) ≤
      if S v then (1 / 4 + lam ^ 2 * Kc) * y v else 1 / 4 * y v := by
  have hLlam : lam ≤ L := by rw [hL]; nlinarith
  have hL0 : 0 < L := hlam.trans_le hLlam
  set Q := ∑ i ∈ C, W (v ++ [i]) with hQ
  have hBL : B * lam * Q = W v / 8 := by rw [hWv, hL]; ring
  have hyv := hy0 v
  have hQ1 : ∑ i ∈ C, (if S (v ++ [i]) then 0 else W (v ++ [i])) +
      ∑ i ∈ C, (if S (v ++ [i]) then W (v ++ [i]) else 0) = Q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hQa : 0 ≤ ∑ i ∈ C, (if S (v ++ [i]) then 0 else W (v ++ [i])) :=
    Finset.sum_nonneg fun i _ => by split_ifs; exacts [le_rfl, hW _]
  have hcard : (C.card : ℝ) ≤ Kc := by exact_mod_cast h1
  by_cases hSv : S v
  · simp only [hSv, ite_true]
    have e1 : ∑ i ∈ C, (if S (v ++ [i]) then 0 else y (v ++ [i])) ≤
        ∑ i ∈ C, (if S (v ++ [i]) then 0 else W (v ++ [i])) + C.card * (lam * y v) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : S (v ++ [i])
      · simpa [h] using mul_nonneg hlam.le hyv
      · simp [h, hsn, hSv]
    have e2 : ∑ i ∈ C, (if S (v ++ [i]) then y (v ++ [i]) else 0) =
        ∑ i ∈ C, (if S (v ++ [i]) then W (v ++ [i]) else 0) +
          (C.filter fun i => S (v ++ [i])).card * (L * y v) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : S (v ++ [i])
      · simp [h, hsn]
      · simp [h]
    have hN : ((C.filter fun i => S (v ++ [i])).card : ℝ) ≤ Ns := by exact_mod_cast h2 hSv
    set a := ∑ i ∈ C, (if S (v ++ [i]) then 0 else W (v ++ [i]))
    set b := ∑ i ∈ C, (if S (v ++ [i]) then W (v ++ [i]) else 0)
    have e3 : lam * a ≤ B * lam * a := by nlinarith [mul_nonneg hlam.le hQa]
    have e4 : B * (lam * (((C.filter fun i => S (v ++ [i])).card : ℝ) * (L * y v))) ≤
        y v / 8 := by
      have : B * (lam * (((C.filter fun i => S (v ++ [i])).card : ℝ) * (L * y v))) =
          (C.filter fun i => S (v ++ [i])).card * (L ^ 2 * y v) / 8 := by rw [hL]; ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ L ^ 2 * y v)
      nlinarith [mul_le_mul_of_nonneg_right hNs hyv]
    have e5 : lam * ((C.card : ℝ) * (lam * y v)) ≤ lam ^ 2 * Kc * y v := by
      have := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ lam ^ 2 * y v)
      nlinarith
    rw [e2]
    have e6 := mul_le_mul_of_nonneg_left e1 hlam.le
    have e7 : B * lam * a + B * lam * b = W v / 8 := by rw [← hBL, ← hQ1]; ring
    nlinarith
  · simp only [hSv, ite_false]
    have e1 : ∑ i ∈ C, (if S (v ++ [i]) then 0 else y (v ++ [i])) +
        ∑ i ∈ C, (if S (v ++ [i]) then y (v ++ [i]) else 0) = Q + C.card * (L * y v) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib, hQ,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : S (v ++ [i]) <;> simp [h, hsn, hSv]
    have ha : 0 ≤ ∑ i ∈ C, (if S (v ++ [i]) then 0 else y (v ++ [i])) :=
      Finset.sum_nonneg fun i _ => by split_ifs; exacts [le_rfl, hy0 _]
    set a := ∑ i ∈ C, (if S (v ++ [i]) then 0 else y (v ++ [i]))
    set b := ∑ i ∈ C, (if S (v ++ [i]) then y (v ++ [i]) else 0)
    have e3 : lam * a ≤ B * lam * a := by nlinarith [mul_nonneg hlam.le ha]
    have hc0 : (C.card : ℝ) ≤ s0 := by exact_mod_cast h0 hSv
    have e4 : B * lam * (C.card * (L * y v)) ≤ y v / 8 := by
      have : B * lam * (C.card * (L * y v)) = C.card * (L ^ 2 * y v) / 8 := by rw [hL]; ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hc0 (by positivity : 0 ≤ L ^ 2 * y v)
      nlinarith [mul_le_mul_of_nonneg_right hs0 hyv]
    have e5 : B * lam * a + B * lam * b = W v / 8 + B * lam * (C.card * (L * y v)) := by
      rw [← hBL, ← mul_add, e1]; ring
    nlinarith

/-- The drift at one vertex, for isolated stars. -/
private lemma drift_II {ch : Tr → Finset ℕ} {t : Tr} {S : List ℕ → Prop} {lam L B Γ : ℝ}
    {s0 Kc Ns : ℕ} (hlam : 0 < lam) (hB : 1 ≤ B) (hL : L = 8 * lam * B) (hΓ : 1 + lam ^ 2 * Kc ≤ Γ)
    (hs0 : L ^ 2 * s0 ≤ 1) (hNs : L ^ 2 * Ns ≤ 1) {W y : List ℕ → ℝ} (hW : ∀ v, 0 ≤ W v)
    (hy : y = pot W fun u v x => (open Classical in if S u ∧ ¬ S v then lam else L) * x)
    {v : List ℕ} (hWv : W v = L * ∑ i ∈ ch (subAt v t), W (v ++ [i]))
    (h0 : ¬ S v → (ch (subAt v t)).card ≤ s0) (h1 : (ch (subAt v t)).card ≤ Kc)
    (h2 : S v → (open Classical in (ch (subAt v t)).filter fun i => S (v ++ [i])).card ≤ Ns) :
    (open Classical in
      lam * Nb ch t (fun v => if S v then 0 else y v) v - (if S v then 0 else y v) -
        Γ * (if S v then y v else 0) + B * totII ch t S lam y v) ≤ 0 := by
  classical
  have hLlam : lam ≤ L := by rw [hL]; nlinarith
  have hL0 : 0 < L := hlam.trans_le hLlam
  have hκ : ∀ (u v : List ℕ) (x : ℝ), 0 ≤ x → 0 ≤ (if S u ∧ ¬ S v then lam else L) * x := by
    intro u v x hx; split_ifs
    · exact mul_nonneg hlam.le hx
    · exact mul_nonneg hL0.le hx
  have hy0 : ∀ v, 0 ≤ y v := by rw [hy]; exact pot_nonneg hW hκ
  have hWy : W v ≤ y v := by rw [hy]; exact le_pot hW hκ v
  have hsn : ∀ (u : List ℕ) (i : ℕ), y (u ++ [i]) = W (u ++ [i]) +
      (if S u ∧ ¬ S (u ++ [i]) then lam else L) * y u := by
    intro u i; rw [hy]; exact pot_snoc _ _ u i
  have hpar := drift_II_parent hlam hB hL hW hy0 hsn v
  have hA := drift_II_children hlam hB hL hs0 hNs hW hy0 hsn hWy hWv h0 h1 h2
  have hyv := hy0 v
  unfold Nb totII
  by_cases hSv : S v
  · simp only [hSv, ite_true, true_and] at hA hpar ⊢
    have := mul_le_mul_of_nonneg_right hΓ hyv
    linarith
  · simp only [hSv, ite_false, false_and] at hA hpar ⊢
    linarith

/-- **Upper bound with isolated stars.** -/
private lemma hitP_le_VII {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 < lam) {s0 Kc Ns : ℕ}
    {P Γ L : ℝ} (hP : P = 4 * lam ^ 2 * Kc) (hΓ : Γ = 1 + lam ^ 2 * Kc)
    (hL : L = 8 * lam * (bigM 1 P Γ + 1)) (hs0 : L ^ 2 * s0 ≤ 1) (hNs : L ^ 2 * Ns ≤ 1)
    (n : ℕ) (t : Tr) :
    hitP ch lam n t ≤ ENNReal.ofReal (bigM 1 P Γ * VII ch s0 Kc Ns L n t) := by
  classical
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hΓ1 : 1 ≤ Γ := by rw [hΓ]; have : 0 ≤ lam ^ 2 * Kc := by positivity
                         linarith
  have hΓ0 : 0 ≤ Γ := zero_le_one.trans hΓ1
  set M := bigM 1 P Γ with hM
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ Real.exp (2 * (1 : ℕ) * (P + Γ)) := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ (P + 2) ^ 1 := by rw [pow_one]; linarith
    rw [hM, bigM]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) (by linarith)
  have hL0 : 0 < L := by rw [hL]; positivity
  set W : List ℕ → ℝ := atV (VII ch s0 Kc Ns L) n t with hW
  obtain ⟨S, hSd⟩ : ∃ S : List ℕ → Prop, ∀ v, S v ↔ (v.length < n ∧ isStar ch s0 (subAt v t) ∧
    ¬ badT ch s0 Kc Ns (subAt v t)) := ⟨_, fun _ => Iff.rfl⟩
  set y : List ℕ → ℝ := pot W (fun u v x => (if S u ∧ ¬ S v then lam else L) * x) with hy
  have hW0 : ∀ v, 0 ≤ W v := fun v => VII_nonneg hL0.le _ _
  have hκ : ∀ (u v : List ℕ) (x : ℝ), 0 ≤ x → 0 ≤ (if S u ∧ ¬ S v then lam else L) * x := by
    intro u v x hx; split_ifs
    · exact mul_nonneg hlam.le hx
    · exact mul_nonneg hL0.le hx
  have hy0 : ∀ v, 0 ≤ y v := pot_nonneg hW0 hκ
  have hWy : ∀ v, W v ≤ y v := le_pot hW0 hκ
  have hyr : y [] = VII ch s0 Kc Ns L n t := by simp [hy, pot_nil, hW, atV]
  set U : Finset (List ℕ) := (clocks ch n t).toRight.filter S with hU
  have hz0 : ∀ u v, 0 ≤ zetaII S lam u v := zetaII_nonneg hlam.le
  set h : St → ℝ := fun s => ∑ v ∈ s.1, (if S v then 0 else y v) +
    ∑ u ∈ U, y u * clus (fun x => x = u) (zetaII S lam u) 1 P Γ s with hh
  have hy0' : ∀ v, 0 ≤ (if S v then 0 else y v) := fun v => by split_ifs; exacts [le_rfl, hy0 v]
  have hsec : ∀ s : St, 0 ≤ ∑ u ∈ U, y u * clus (fun x => x = u) (zetaII S lam u) 1 P Γ s :=
    fun s => Finset.sum_nonneg fun u _ => mul_nonneg (hy0 u) (clus_nonneg (hz0 u) hP0 hΓ0 s)
  have hmain := hitP_le hlam (ch := ch) (n := n) (t := t)
    (D := {v | n ≤ v.length ∨ badT ch s0 Kc Ns (subAt v t)}) (fun v hv => Or.inl hv) (h := h)
    (fun s _ => add_nonneg (Finset.sum_nonneg fun v _ => hy0' v) (hsec s)) ?_ ?_
  · refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcl : ∀ u, clus (fun x => x = u) (zetaII S lam u) 1 P Γ ({[]}, {[]}) ≤
        if ([] : List ℕ) = u then M else 0 := by
      intro u
      have hz : zetaII S lam u [] = 0 := by simp [zetaII]
      by_cases hu : ([] : List ℕ) = u
      · subst hu
        have e : ∀ x : ℝ, M * (1 - Real.exp x) + 0 ≤ M := fun x => by
          nlinarith [Real.exp_pos x]
        rw [ite_eq_left rfl]
        simp only [clus, Finset.sum_singleton, hz]
        exact e _
      · simp [clus, hz, hu, Finset.filter_singleton]
    have h1 : ∑ u ∈ U, y u * clus (fun x => x = u) (zetaII S lam u) 1 P Γ ({[]}, {[]}) ≤
        if S [] then y [] * M else 0 := by
      calc _ ≤ ∑ u ∈ U, y u * (if ([] : List ℕ) = u then M else 0) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hcl u) (hy0 u)
        _ = if ([] : List ℕ) ∈ U then y [] * M else 0 := by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
        _ ≤ _ := by
            split_ifs with h1 h2 h2
            · exact le_rfl
            · exact absurd (Finset.mem_filter.1 h1).2 h2
            · exact mul_nonneg (hy0 _) (by linarith)
            · exact le_rfl
    simp only [hh, Finset.sum_singleton]
    rw [← hyr]
    have := hy0 []
    split_ifs at h1 ⊢ <;> nlinarith
  · rintro s - ⟨v, hv, hvD⟩
    have hSv : ¬ S v := by
      intro h
      obtain ⟨h1, -, h3⟩ := (hSd v).1 h
      rcases hvD with h | h
      · exact absurd h1 (not_lt.2 h)
      · exact h3 h
    have h1 : 1 ≤ W v := by
      simp only [hW, atV]
      rcases hvD with h | h
      · rw [Nat.sub_eq_zero_of_le h]; simp [VII]
      · rcases Nat.eq_zero_or_pos (n - v.length) with h0 | h0
        · rw [h0]; simp [VII]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
          rw [hm]; simp [VII, h]
    have h2 := Finset.single_le_sum (fun v _ => hy0' v) hv
    simp only [hSv, ite_false] at h2
    have h3 := hsec s
    have h4 := hWy v
    simp only [hh]; linarith
  · intro s hs hsD
    have hgen : gen ch lam n t h s ≤ ∑ v ∈ s.1, (lam * Nb ch t (fun v => if S v then 0 else y v) v -
        (if S v then 0 else y v)) + ∑ u ∈ U, y u * (-Γ * ((s.1.filter fun x => x = u).card : ℝ) +
          (M + 1) * ∑ v ∈ s.1 with ¬ v = u, costII ch t S lam u v) := by
      rw [hh, gen_add, gen_sum_mul]
      refine add_le_add (gen_sum_le hlam.le hs hy0') (Finset.sum_le_sum fun u hu => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (hy0 u)
      have hSu : S u := (Finset.mem_filter.1 hu).2
      refine le_of_le_of_eq (gen_clus_le (S := fun x => x = u) (e := costII ch t S lam u) (k := 1)
        hlam.le hs (hz0 u) ?_ (costII_nonneg hlam.le u) hP0 hΓ0 ?_ ?_ ?_) (by congr!)
      · rintro v rfl; simp [zetaII, hSu]
      · exact Finset.card_le_one.2 fun a ha b hb =>
          ((@Finset.mem_filter _ _ (_) _ _).1 ha).2.trans
            ((@Finset.mem_filter _ _ (_) _ _).1 hb).2.symm
      · rintro v hv rfl
        have hvK : (ch (subAt v t)).card ≤ Kc := not_lt.1 fun h => ((hSd _).1 hSu).2.2 (Or.inl h)
        have hvK' : ((ch (subAt v t)).card : ℝ) ≤ Kc := by exact_mod_cast hvK
        have h1 : ∑ i ∈ ch (subAt v t), (if v ++ [i] = v then (1 : ℝ) else
            zetaII S lam v (v ++ [i])) ≤ (ch (subAt v t)).card * (4 * lam) := by
          rw [← nsmul_eq_mul]
          refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
          rw [ite_eq_right (by simp), zetaII]
          split_ifs <;> linarith
        have h2 : (if v = [] then (0 : ℝ) else if v.dropLast = v then 1 else
            zetaII S lam v v.dropLast) = 0 := by
          rcases List.eq_nil_or_concat' v with hv | ⟨u, i, hv⟩
          · simp [hv]
          · replace hv : v = u ++ [i] := by simpa using hv
            have h3 : v ≠ [] := by rw [hv]; simp
            have h4 : v.dropLast ≠ v := fun h => by
              have := congrArg List.length h
              rw [hv] at this; simp at this
            have h5 : v.dropLast.dropLast ≠ v := fun h => by
              have := congrArg List.length h
              rw [hv] at this; simp at this
            simp [h3, h4, zetaII, h5]
        suffices h : lam * Nb ch t (fun x => if x = v then 1 else zetaII S lam v x) v ≤ P by
          convert h
        rw [Nb, h2, add_zero, hP]
        calc _ ≤ lam * ((ch (subAt v t)).card * (4 * lam)) := mul_le_mul_of_nonneg_left h1 hlam.le
          _ ≤ lam * (Kc * (4 * lam)) := by gcongr
          _ = _ := by ring
      · intro v _ hvu
        convert zb_sum_le (S := S) hlam.le hvu
    refine hgen.trans ?_
    have h1 : ∑ u ∈ U, y u * ((s.1.filter fun x => x = u).card : ℝ) =
        ∑ v ∈ s.1, if S v then y v else 0 := by
      have : ∀ u ∈ U, y u * ((s.1.filter fun x => x = u).card : ℝ) =
          ∑ v ∈ s.1, if v = u then y u else 0 := by
        intro u _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.sum_ite_eq]
      have : v ∈ U ↔ S v := by
        simp only [hU, Finset.mem_filter, Finset.mem_toRight]
        exact ⟨fun h => h.2, fun h => ⟨hs v hv, h⟩⟩
      simp only [this]
    have h2 : ∑ u ∈ U, y u * ∑ v ∈ s.1 with ¬ v = u, costII ch t S lam u v ≤
        ∑ v ∈ s.1, totII ch t S lam y v := by
      calc _ ≤ ∑ u ∈ U, y u * ∑ v ∈ s.1, costII ch t S lam u v :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun v _ _ => costII_nonneg hlam.le u v) (hy0 u)
        _ = ∑ v ∈ s.1, ∑ u ∈ U, y u * costII ch t S lam u v := by
            simp only [Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ _ := Finset.sum_le_sum fun v _ =>
            sum_costII_le hlam.le hy0 (fun u hu => (Finset.mem_filter.1 hu).2) v
    have h3 : ∑ u ∈ U, y u * (-Γ * ((s.1.filter fun x => x = u).card : ℝ) +
        (M + 1) * ∑ v ∈ s.1 with ¬ v = u, costII ch t S lam u v) ≤
        ∑ v ∈ s.1, (-(Γ * (if S v then y v else 0)) + (M + 1) * totII ch t S lam y v) := by
      have e1 : ∑ u ∈ U, y u * (-Γ * ((s.1.filter fun x => x = u).card : ℝ) +
          (M + 1) * ∑ v ∈ s.1 with ¬ v = u, costII ch t S lam u v) =
          -Γ * ∑ u ∈ U, y u * ((s.1.filter fun x => x = u).card : ℝ) +
          (M + 1) * ∑ u ∈ U, y u * ∑ v ∈ s.1 with ¬ v = u, costII ch t S lam u v := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [e1, h1, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, neg_mul]
      have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ M + 1)
      linarith
    refine (add_le_add le_rfl h3).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun v hv => ?_
    have hvD := hsD v hv
    simp only [Set.mem_ofPred_eq, not_or, not_le] at hvD
    obtain ⟨hvn, hvb⟩ := hvD
    have hWv : W v = L * ∑ i ∈ ch (subAt v t), W (v ++ [i]) := by
      simp only [hW, atV_snoc]
      rw [atV_eq _ _ hvn]
      simp only [VII, hvb, ite_false]
    have hd := drift_II (ch := ch) (t := t) (S := S) (B := M + 1) hlam (by linarith) hL hΓ.ge
      hs0 hNs hW0 hy hWv
      (fun h => not_lt.1 fun h' => h ((hSd v).2 ⟨hvn, h', hvb⟩)) (not_lt.1 fun h => hvb (Or.inl h))
      (fun _ => ?_)
    · linarith
    · refine (Finset.card_le_card fun i hi => ?_).trans (not_lt.1 fun h => hvb (Or.inr h))
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨h4, by have := ((hSd _).1 h5).2.1; rwa [subAt_snoc] at this⟩

/-! ### Upper bound for trees with few stars -/

/-- The number of vertices at depth `n`. -/
private noncomputable def Zn (ch : Tr → Finset ℕ) : ℕ → Tr → ℝ
  | 0, _ => 1
  | n + 1, t => ∑ i ∈ ch t, Zn ch n (sub i t)

open Classical in
/-- The number of stars at depth less than `n`. -/
private noncomputable def Nst (ch : Tr → Finset ℕ) (s0 : ℕ) : ℕ → Tr → ℝ
  | 0, _ => 0
  | n + 1, t => (if isStar ch s0 t then 1 else 0) + ∑ i ∈ ch t, Nst ch s0 n (sub i t)

open Classical in
/-- The potential of the vertices at depth `n`, for paths that avoid the stars. -/
private noncomputable def VY (ch : Tr → Finset ℕ) (s0 : ℕ) (a : ℝ) : ℕ → Tr → ℝ
  | 0, _ => 1
  | n + 1, t => if isStar ch s0 t then 0 else a * ∑ i ∈ ch t, VY ch s0 a n (sub i t)

open Classical in
/-- The potential of the stars at depth less than `n`. -/
private noncomputable def VZ (ch : Tr → Finset ℕ) (s0 : ℕ) (a : ℝ) : ℕ → Tr → ℝ
  | 0, _ => 0
  | n + 1, t => if isStar ch s0 t then 1 else a * ∑ i ∈ ch t, VZ ch s0 a n (sub i t)

private lemma Zn_nonneg (ch : Tr → Finset ℕ) (n : ℕ) (t : Tr) : 0 ≤ Zn ch n t := by
  induction n generalizing t with
  | zero => simp [Zn]
  | succ n ih => exact Finset.sum_nonneg fun i _ => ih _

private lemma Nst_nonneg (ch : Tr → Finset ℕ) (s0 n : ℕ) (t : Tr) : 0 ≤ Nst ch s0 n t := by
  induction n generalizing t with
  | zero => simp [Nst]
  | succ n ih =>
    exact add_nonneg (by split_ifs <;> simp) (Finset.sum_nonneg fun i _ => ih _)

private lemma VY_nonneg {ch : Tr → Finset ℕ} {s0 : ℕ} {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (t : Tr) :
    0 ≤ VY ch s0 a n t := by
  induction n generalizing t with
  | zero => simp [VY]
  | succ n ih =>
    simp only [VY]; split_ifs
    · exact le_rfl
    · exact mul_nonneg ha (Finset.sum_nonneg fun i _ => ih _)

private lemma VZ_nonneg {ch : Tr → Finset ℕ} {s0 : ℕ} {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (t : Tr) :
    0 ≤ VZ ch s0 a n t := by
  induction n generalizing t with
  | zero => simp [VZ]
  | succ n ih =>
    simp only [VZ]; split_ifs
    · exact zero_le_one
    · exact mul_nonneg ha (Finset.sum_nonneg fun i _ => ih _)

private lemma VY_le {ch : Tr → Finset ℕ} {s0 : ℕ} {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (t : Tr) :
    VY ch s0 a n t ≤ a ^ n * Zn ch n t := by
  induction n generalizing t with
  | zero => simp [VY, Zn]
  | succ n ih =>
    simp only [VY]; split_ifs
    · exact mul_nonneg (pow_nonneg ha _) (Zn_nonneg _ _ _)
    · calc _ ≤ a * ∑ i ∈ ch t, a ^ n * Zn ch n (sub i t) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih _) ha
        _ = _ := by rw [← Finset.mul_sum, Zn, pow_succ]; ring

private lemma VZ_le {ch : Tr → Finset ℕ} {s0 : ℕ} {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ)
    (t : Tr) : VZ ch s0 a n t ≤ Nst ch s0 n t := by
  induction n generalizing t with
  | zero => simp [VZ, Nst]
  | succ n ih =>
    have h0 : 0 ≤ ∑ i ∈ ch t, Nst ch s0 n (sub i t) :=
      Finset.sum_nonneg fun i _ => Nst_nonneg _ _ _ _
    simp only [VZ, Nst]; split_ifs
    · linarith
    · have h1 : ∑ i ∈ ch t, VZ ch s0 a n (sub i t) ≤ ∑ i ∈ ch t, Nst ch s0 n (sub i t) :=
        Finset.sum_le_sum fun i _ => ih _
      have h2 : 0 ≤ ∑ i ∈ ch t, VZ ch s0 a n (sub i t) :=
        Finset.sum_nonneg fun i _ => VZ_nonneg ha _ _
      nlinarith

/-- A nonnegative family which dominates the sum over the children is largest at the root. -/
private lemma atV_le {ch : Tr → Finset ℕ} {F : ℕ → Tr → ℝ} (h0 : ∀ n t, 0 ≤ F n t)
    (hF : ∀ n t, ∑ i ∈ ch t, F n (sub i t) ≤ F (n + 1) t) {n : ℕ} {t : Tr} {v : List ℕ}
    (hv : IsV ch t v) (hn : v.length ≤ n) : atV F n t v ≤ F n t := by
  induction v generalizing n t with
  | nil => simp [atV]
  | cons i v ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp at hn; omega : n ≠ 0)
    have h1 := ih (n := m) hv.2 (by simpa using hn)
    have h2 := Finset.single_le_sum (f := fun i => F m (sub i t)) (fun i _ => h0 _ _) hv.1
    refine le_trans (le_of_eq ?_) (h1.trans (h2.trans (hF m t)))
    simp [atV, subAt_cons]

open Classical in
private lemma card_star_le {ch : Tr → Finset ℕ} {s0 n : ℕ} {t : Tr} {B : Finset (List ℕ)}
    (hB : ∀ v ∈ B, v.length < n ∧ IsV ch t v ∧ isStar ch s0 (subAt v t)) :
    (B.card : ℝ) ≤ Nst ch s0 n t := by
  have key : ∀ (n : ℕ) (t : Tr), Nst ch s0 n t = ∑ c ∈ clocks ch n t, (Sum.elim (fun _ => (0 : ℝ))
      (fun v => if v.length < n ∧ isStar ch s0 (subAt v t) then 1 else 0) c) := by
    intro n
    induction n with
    | zero => intro t; simp [Nst, clocks]
    | succ n ih =>
      intro t
      rw [sum_clocks_succ, Nst]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih]
        simp only [dn, up, Sum.elim_inl, zero_add]
        refine Finset.sum_congr rfl fun c _ => ?_
        rcases c with e | v
        · simp [shc]
        · simp [shc, subAt_cons]
  rw [key]
  have h1 : (B.card : ℝ) = ∑ c ∈ B.map ⟨Sum.inr, Sum.inr_injective⟩,
      (Sum.elim (fun _ : EdgeIdx => (0 : ℝ))
        (fun v => if v.length < n ∧ isStar ch s0 (subAt v t) then 1 else 0) c) := by
    rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Sum.elim_inr]
    rw [Finset.sum_congr rfl fun v hv => ite_eq_left ⟨(hB v hv).1, (hB v hv).2.2⟩]
    simp
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hc
    exact inr_mem_clocks.2 ⟨(hB v hv).1.le, (hB v hv).2.1⟩
  · rintro (e | v) _ _
    · simp
    · simp only [Sum.elim_inr]; split_ifs <;> simp

private lemma gen_const_mul (ch : Tr → Finset ℕ) (lam : ℝ) (n : ℕ) (t : Tr) (a : ℝ) (f : St → ℝ)
    (s : St) : gen ch lam n t (fun s => a * f s) s = a * gen ch lam n t f s := by
  simp only [gen, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **Upper bound for trees with few stars** and no star just before depth `d`. -/
private lemma hitP_le_III {ch : Tr → Finset ℕ} {lam a P : ℝ} (hlam : 0 < lam) {s0 K k l d : ℕ}
    (ha : a = 8 * lam) (ha1 : a ≤ 1 / 2) (hs0 : 32 * lam ^ 2 * s0 ≤ 1)
    (hk : lam * (3 * k + 2) ≤ 1) (hP : P = 8 * lam ^ 2 * K + 1) {t : Tr} (hld : l ≤ d)
    (hK : ∀ v, IsV ch t v → v.length < d → (ch (subAt v t)).card ≤ K)
    (hNk : Nst ch s0 d t ≤ k)
    (hann : ∀ v, IsV ch t v → d < v.length + l → v.length < d → ¬ isStar ch s0 (subAt v t)) :
    hitP ch lam d t ≤ ENNReal.ofReal ((bigM k P 1 + 2 * k + 3) * (a ^ l * Zn ch d t)) := by
  classical
  have ha0 : 0 < a := by rw [ha]; positivity
  have hP1 : 1 ≤ P := by rw [hP]; have : 0 ≤ 8 * lam ^ 2 * (K : ℝ) := by positivity
                         linarith
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set M := bigM k P 1 with hM
  have hM0 : 0 ≤ M := bigM_nonneg hP0 zero_le_one
  set Y := a ^ l * Zn ch d t with hY
  have hY0 : 0 ≤ Y := mul_nonneg (pow_nonneg ha0.le _) (Zn_nonneg _ _ _)
  obtain ⟨S, hSd⟩ : ∃ S : List ℕ → Prop, ∀ v, S v ↔ (v.length < d ∧ isStar ch s0 (subAt v t)) :=
    ⟨_, fun _ => Iff.rfl⟩
  -- the potential of depth `d`
  set W : List ℕ → ℝ := atV (VY ch s0 a) d t with hW
  set y : List ℕ → ℝ := pot W (fun u _ x => (if S u then 0 else a) * x) with hy
  have hW0 : ∀ v, 0 ≤ W v := fun v => VY_nonneg ha0.le _ _
  have hκ : ∀ (u _v : List ℕ) (x : ℝ), 0 ≤ x → 0 ≤ (if S u then 0 else a) * x := by
    intro u v x hx; split_ifs
    · simp
    · exact mul_nonneg ha0.le hx
  have hy0 : ∀ v, 0 ≤ y v := pot_nonneg hW0 hκ
  have hWy : ∀ v, W v ≤ y v := le_pot hW0 hκ
  have hys : ∀ u i, y (u ++ [i]) = W (u ++ [i]) + (if S u then 0 else a) * y u :=
    fun u i => pot_snoc _ _ u i
  -- the potential of the stars
  set W' : List ℕ → ℝ := atV (VZ ch s0 a) d t with hW'
  set z : List ℕ → ℝ := pot W' (fun u _ x => a * (if S u then 1 else x)) with hz
  have hW'0 : ∀ v, 0 ≤ W' v := fun v => VZ_nonneg ha0.le _ _
  have hκ' : ∀ (u _v : List ℕ) (x : ℝ), 0 ≤ x → 0 ≤ a * (if S u then 1 else x) := by
    intro u v x hx; split_ifs
    · linarith
    · exact mul_nonneg ha0.le hx
  have hz0 : ∀ v, 0 ≤ z v := pot_nonneg hW'0 hκ'
  have hWz : ∀ v, W' v ≤ z v := le_pot hW'0 hκ'
  have hzs : ∀ u i, z (u ++ [i]) = W' (u ++ [i]) + a * (if S u then 1 else z u) :=
    fun u i => pot_snoc _ _ u i
  set ζ : List ℕ → ℝ := fun v => if S v then 0 else z v with hζ
  have hζ0 : ∀ v, 0 ≤ ζ v := fun v => by simp only [hζ]; split_ifs; exacts [le_rfl, hz0 v]
  have hζS : ∀ v, S v → ζ v = 0 := fun v hv => by simp [hζ, hv]
  have hy0' : ∀ v, 0 ≤ (if S v then 0 else y v) := fun v => by split_ifs; exacts [le_rfl, hy0 v]
  -- bounds
  have hZle : ∀ v, IsV ch t v → v.length ≤ d → atV (Zn ch) d t v ≤ Zn ch d t := fun v hv hn =>
    atV_le (Zn_nonneg ch) (fun n t => le_rfl) hv hn
  have hNle : ∀ v, IsV ch t v → v.length ≤ d → atV (Nst ch s0) d t v ≤ k := fun v hv hn =>
    (atV_le (Nst_nonneg ch s0) (fun n t => by
      simp only [Nst]; split_ifs <;> linarith) hv hn).trans hNk
  have hWY : ∀ v, IsV ch t v → v.length + l ≤ d → W v ≤ Y := by
    intro v hv hn
    refine (VY_le ha0.le _ _).trans ?_
    refine mul_le_mul ?_ (hZle v hv (by omega)) (Zn_nonneg _ _ _) (pow_nonneg ha0.le _)
    exact pow_le_pow_of_le_one ha0.le (by linarith) (by omega)
  have hyY : ∀ v, IsV ch t v → v.length + l ≤ d → y v ≤ 2 * Y := by
    intro v
    induction v using List.reverseRecOn with
    | nil => intro hv hn; have := hWY [] hv hn; simp only [hy, pot_nil]; linarith
    | append_singleton u i ih =>
      intro hv hn
      have h1 := hWY _ hv hn
      have h2 := ih (IsV_snoc.1 hv).1 (by simp at hn; omega)
      have h3 := hy0 u
      rw [hys]
      split_ifs
      · linarith
      · nlinarith
  have hW'k : ∀ v, IsV ch t v → v.length ≤ d → W' v ≤ k := fun v hv hn =>
    (VZ_le ha0.le (by linarith) _ _).trans (hNle v hv hn)
  have hzb : ∀ v, IsV ch t v → v.length ≤ d → (if S v then 1 else ζ v) ≤ 2 * k + 2 := by
    intro v
    induction v using List.reverseRecOn with
    | nil =>
      intro hv hn
      have := hW'k [] hv hn
      simp only [hζ, hz, pot_nil]; split_ifs <;> linarith
    | append_singleton u i ih =>
      intro hv hn
      have h1 := hW'k _ hv hn
      have h2 := ih (IsV_snoc.1 hv).1 (by simp at hn; omega)
      by_cases hS : S (u ++ [i])
      · simp only [hS, ite_true]; linarith
      · simp only [hζ, hS, ite_false, hzs]
        by_cases hu : S u
        · simp only [hu, ite_true]; linarith
        · simp only [hζ, hu, ite_false] at h2 ⊢
          have := hz0 u
          nlinarith
  -- the recursions
  have hcard : ∀ v, v.length < d → ¬ S v → ((ch (subAt v t)).card : ℝ) ≤ s0 := fun v hv h => by
    exact_mod_cast not_lt.1 fun h' => h ((hSd v).2 ⟨hv, h'⟩)
  have hWr : ∀ v, v.length < d → ¬ S v → W v = a * ∑ i ∈ ch (subAt v t), W (v ++ [i]) := by
    intro v hv h
    have : ¬ isStar ch s0 (subAt v t) := fun h' => h ((hSd v).2 ⟨hv, h'⟩)
    simp only [hW, atV_snoc]
    rw [atV_eq _ _ hv]
    simp only [VY, this, ite_false]
  have hW'r : ∀ v, v.length < d → ¬ S v → W' v = a * ∑ i ∈ ch (subAt v t), W' (v ++ [i]) := by
    intro v hv h
    have : ¬ isStar ch s0 (subAt v t) := fun h' => h ((hSd v).2 ⟨hv, h'⟩)
    simp only [hW', atV_snoc]
    rw [atV_eq _ _ hv]
    simp only [VZ, this, ite_false]
  set h : St → ℝ := fun s => ∑ v ∈ s.1, (if S v then 0 else y v) + Y * clus S ζ k P 1 s with hh
  have hmain := hitP_le hlam (ch := ch) (n := d) (t := t) (D := {v | d ≤ v.length})
    (fun v hv => hv) (h := h)
    (fun s _ => add_nonneg (Finset.sum_nonneg fun v _ => hy0' v)
      (mul_nonneg hY0 (clus_nonneg hζ0 hP0 zero_le_one s))) ?_ ?_
  · refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (if S [] then 0 else y []) ≤ Y := by
      have := hWY [] trivial (by simpa using hld)
      split_ifs
      · exact hY0
      · simpa [hy, pot_nil] using this
    have h2 : ζ [] ≤ 2 * k + 2 := by
      have := hzb [] trivial (by simp)
      by_cases hS : S []
      · rw [hζS _ hS]; linarith
      · simpa [hS] using this
    have h3 : clus S ζ k P 1 ({[]}, {[]}) ≤ M + (2 * k + 2) := by
      have e : ∀ x : ℝ, M * (1 - Real.exp x) ≤ M := fun x => by nlinarith [Real.exp_pos x]
      simp only [clus, Finset.sum_singleton]
      exact add_le_add (e _) h2
    simp only [hh, Finset.sum_singleton]
    nlinarith [mul_le_mul_of_nonneg_left h3 hY0]
  · rintro s - ⟨v, hv, hvD⟩
    have hvD' : d ≤ v.length := hvD
    have hSv : ¬ S v := fun h => absurd ((hSd v).1 h).1 (not_lt.2 hvD')
    have h1 : 1 ≤ W v := by
      simp only [hW, atV]; rw [Nat.sub_eq_zero_of_le hvD']; simp [VY]
    have h2 := Finset.single_le_sum (fun v _ => hy0' v) hv
    simp only [hSv, ite_false] at h2
    have h3 := mul_nonneg hY0 (clus_nonneg hζ0 hP0 zero_le_one s : 0 ≤ clus S ζ k P 1 s)
    have h4 := hWy v
    simp only [hh]; linarith
  · intro s hs hsD
    have hsV : ∀ v ∈ s.1, IsV ch t v ∧ v.length < d := fun v hv =>
      ⟨(inr_mem_clocks.1 (hs v hv)).2, not_le.1 (hsD v hv)⟩
    have hpar : ∀ (q : List ℕ → ℝ) v, Nb ch t q v = ∑ i ∈ ch (subAt v t), q (v ++ [i]) +
        if v = [] then 0 else q v.dropLast := fun q v => rfl
    have hclus : gen ch lam d t (clus S ζ k P 1) s ≤ -1 * (s.1.filter S).card := by
      have := gen_clus_le (S := S) (ζ := ζ) (e := fun _ => 0) (k := k) (P := P) (Γ := 1) hlam.le hs
        hζ0 hζS (fun _ => le_rfl) hP0 zero_le_one ?_ ?_ ?_
      · simpa using this
      · have h1 : ((s.1.filter S).card : ℝ) ≤ Nst ch s0 d t := card_star_le fun v hv => by
          obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hv
          exact ⟨(hsV v h2).2, (hsV v h2).1, ((hSd v).1 h3).2⟩
        exact_mod_cast h1.trans hNk
      · intro v hv hS
        obtain ⟨hvV, hvd⟩ := hsV v hv
        have hc := hK v hvV hvd
        have hc' : ((ch (subAt v t)).card : ℝ) ≤ K := by exact_mod_cast hc
        have h1 : ∑ i ∈ ch (subAt v t), (if S (v ++ [i]) then 1 else ζ (v ++ [i])) ≤
            k + K * a := by
          have e1 : ∑ i ∈ ch (subAt v t), (if S (v ++ [i]) then 1 else ζ (v ++ [i])) ≤
              ∑ i ∈ ch (subAt v t), (atV (Nst ch s0) d t (v ++ [i]) + a) := by
            refine Finset.sum_le_sum fun i hi => ?_
            by_cases h : S (v ++ [i])
            · simp only [h, ite_true]
              obtain ⟨h3, h4⟩ := (hSd _).1 h
              rw [atV_eq _ _ h3]
              simp only [Nst, h4, ite_true]
              have : 0 ≤ ∑ j ∈ ch (subAt (v ++ [i]) t),
                Nst ch s0 (d - (v ++ [i]).length - 1) (sub j (subAt (v ++ [i]) t)) :=
                Finset.sum_nonneg fun _ _ => Nst_nonneg _ _ _ _
              linarith
            · simp only [hζ, h, ite_false, hzs, hS, ite_true, mul_one]
              exact add_le_add (VZ_le ha0.le (by linarith) _ _) le_rfl
          refine e1.trans ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right hc' ha0.le)
          refine le_trans ?_ (hNle v hvV hvd.le)
          simp only [atV_snoc]
          rw [atV_eq _ _ hvd]
          simp only [Nst]; split_ifs <;> linarith
        have h2 : (if v = [] then (0 : ℝ) else if S v.dropLast then 1 else ζ v.dropLast) ≤
            2 * k + 2 := by
          rcases List.eq_nil_or_concat v with rfl | ⟨u, i, rfl⟩
          · rw [ite_eq_left rfl]; positivity
          · have h3 : u ++ [i] ≠ [] := by simp
            simp only [List.concat_eq_append, h3, ite_false, List.dropLast_concat] at hvV hvd ⊢
            exact hzb u (IsV_snoc.1 hvV).1 (by simp at hvd; omega)
        rw [hpar, hP]
        have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hlam.le
        rw [ha] at this
        nlinarith
      · intro v hv hS
        obtain ⟨hvV, hvd⟩ := hsV v hv
        have hzv := hz0 v
        have hc := hcard v hvd hS
        have hr := hW'r v hvd hS
        have h1 : ∑ i ∈ ch (subAt v t), (if S (v ++ [i]) then 1 else ζ (v ++ [i])) ≤
            ∑ i ∈ ch (subAt v t), W' (v ++ [i]) + s0 * (a * z v) := by
          have e1 : ∑ i ∈ ch (subAt v t), (if S (v ++ [i]) then 1 else ζ (v ++ [i])) ≤
              ∑ i ∈ ch (subAt v t), (W' (v ++ [i]) + a * z v) := by
            refine Finset.sum_le_sum fun i hi => ?_
            by_cases h : S (v ++ [i])
            · simp only [h, ite_true]
              obtain ⟨h3, h4⟩ := (hSd _).1 h
              have : W' (v ++ [i]) = 1 := by
                rw [hW', atV_eq _ _ h3]; simp only [VZ, h4, ite_true]
              rw [this]
              have := mul_nonneg ha0.le hzv
              linarith
            · simp only [hζ, h, ite_false, hzs, hS]; exact le_rfl
          refine e1.trans ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (mul_nonneg ha0.le hzv))
        have h2 : a * (if v = [] then (0 : ℝ) else if S v.dropLast then 1 else ζ v.dropLast) ≤
            z v - W' v := by
          rcases List.eq_nil_or_concat v with rfl | ⟨u, i, rfl⟩
          · simp [hz, pot_nil]
          · have h3 : u ++ [i] ≠ [] := by simp
            simp only [List.concat_eq_append, h3, ite_false, List.dropLast_concat, hzs, hζ]
            split_ifs <;> linarith
        have h4 := hWz v
        have h5 : ζ v = z v := by simp [hζ, hS]
        rw [hpar, h5, add_zero]
        have h6 := mul_le_mul_of_nonneg_left h1 hlam.le
        have h7 : lam * (s0 * (a * z v)) ≤ z v / 4 := by
          have : lam * (s0 * (a * z v)) = 32 * lam ^ 2 * s0 * z v / 4 := by rw [ha]; ring
          rw [this]; nlinarith
        have h8 : 8 * (lam * ∑ i ∈ ch (subAt v t), W' (v ++ [i])) = W' v := by rw [hr, ha]; ring
        have h9 : 8 * (lam * (if v = [] then (0 : ℝ) else if S v.dropLast then 1 else
            ζ v.dropLast)) ≤ z v - W' v := by rw [ha] at h2; linarith
        linarith
    rw [hh, gen_add, gen_const_mul]
    have hA := gen_sum_le hlam.le hs hy0'
    have hB := mul_le_mul_of_nonneg_left hclus hY0
    have hC : ((s.1.filter S).card : ℝ) = ∑ v ∈ s.1, if S v then 1 else 0 := by simp
    refine (add_le_add hA hB).trans ?_
    rw [hC, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun v hv => ?_
    obtain ⟨hvV, hvd⟩ := hsV v hv
    have hyv := hy0 v
    by_cases hS : S v
    · simp only [hS, ite_true, hpar]
      have hle : v.length + l ≤ d := by
        by_contra h; exact hann v hvV (by omega) hvd ((hSd v).1 hS).2
      have h1 : ∑ i ∈ ch (subAt v t), (if S (v ++ [i]) then 0 else y (v ++ [i])) ≤
          ∑ i ∈ ch (subAt v t), W (v ++ [i]) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : S (v ++ [i])
        · simp only [h, ite_true]; exact hW0 _
        · simp only [h, ite_false, hys, hS, ite_true, zero_mul, add_zero]; exact le_rfl
      have h2 : a * ∑ i ∈ ch (subAt v t), W (v ++ [i]) ≤ Y := by
        have e1 : ∑ i ∈ ch (subAt v t), W (v ++ [i]) ≤
            a ^ (d - v.length - 1) * atV (Zn ch) d t v := by
          rw [atV_eq _ _ hvd, Zn, Finset.mul_sum]
          simp only [hW, atV_snoc]
          exact Finset.sum_le_sum fun i _ => VY_le ha0.le _ _
        have e2 := mul_le_mul_of_nonneg_left e1 ha0.le
        refine e2.trans ?_
        rw [← mul_assoc, ← pow_succ']
        refine mul_le_mul ?_ (hZle v hvV hvd.le) (Zn_nonneg _ _ _) (pow_nonneg ha0.le _)
        exact pow_le_pow_of_le_one ha0.le (by linarith) (by omega)
      have h3 : (if v = [] then (0 : ℝ) else if S v.dropLast then 0 else y v.dropLast) ≤ 2 * Y := by
        rcases List.eq_nil_or_concat v with rfl | ⟨u, i, rfl⟩
        · simpa using hY0
        · have h3 : u ++ [i] ≠ [] := by simp
          simp only [List.concat_eq_append, h3, ite_false, List.dropLast_concat] at hvV hle ⊢
          split_ifs
          · linarith
          · exact hyY u (IsV_snoc.1 hvV).1 (by simp at hle; omega)
      have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h3) hlam.le
      have h5 : 8 * (lam * ∑ i ∈ ch (subAt v t), W (v ++ [i])) ≤ Y := by rw [ha] at h2; linarith
      have h6 : 8 * lam * Y ≤ 1 / 2 * Y := by
        rw [← ha]; exact mul_le_mul_of_nonneg_right ha1 hY0
      linarith
    · simp only [hS, ite_false, hpar]
      have hr := hWr v hvd hS
      have hc := hcard v hvd hS
      have h1 : ∑ i ∈ ch (subAt v t), (if S (v ++ [i]) then 0 else y (v ++ [i])) ≤
          ∑ i ∈ ch (subAt v t), W (v ++ [i]) + s0 * (a * y v) := by
        have e1 : ∑ i ∈ ch (subAt v t), (if S (v ++ [i]) then 0 else y (v ++ [i])) ≤
            ∑ i ∈ ch (subAt v t), (W (v ++ [i]) + a * y v) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : S (v ++ [i])
          · simp only [h, ite_true]; exact add_nonneg (hW0 _) (mul_nonneg ha0.le hyv)
          · simp only [h, ite_false, hys, hS]; exact le_rfl
        refine e1.trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (mul_nonneg ha0.le hyv))
      have h2 : a * (if v = [] then (0 : ℝ) else if S v.dropLast then 0 else y v.dropLast) ≤
          y v - W v := by
        rcases List.eq_nil_or_concat v with rfl | ⟨u, i, rfl⟩
        · simp [hy, pot_nil]
        · have h3 : u ++ [i] ≠ [] := by simp
          simp only [List.concat_eq_append, h3, ite_false, List.dropLast_concat, hys]
          split_ifs <;> linarith
      have h6 := mul_le_mul_of_nonneg_left h1 hlam.le
      have h7 : lam * (s0 * (a * y v)) ≤ y v / 4 := by
        have : lam * (s0 * (a * y v)) = 32 * lam ^ 2 * s0 * y v / 4 := by rw [ha]; ring
        rw [this]; nlinarith
      have h8 : 8 * (lam * ∑ i ∈ ch (subAt v t), W (v ++ [i])) = W v := by rw [hr, ha]; ring
      have h9 : 8 * (lam * (if v = [] then (0 : ℝ) else if S v.dropLast then 0 else
          y v.dropLast)) ≤ y v - W v := by rw [ha] at h2; linarith
      have h10 := hW0 v
      rw [mul_add]
      linarith

/-! ### Lower bound without stars -/

/-- The lower bound for the probability to reach depth `n`. -/
private noncomputable def sA (ch : Tr → Finset ℕ) (m : ℝ) : ℕ → Tr → ℝ
  | 0, _ => 1
  | n + 1, t => m * ∑ i ∈ ch t, sA ch m n (sub i t) / (1 + m * ∑ i ∈ ch t, sA ch m n (sub i t))

private lemma sA_succ (ch : Tr → Finset ℕ) (m : ℝ) (n : ℕ) (t : Tr) : sA ch m (n + 1) t =
    (m * ∑ i ∈ ch t, sA ch m n (sub i t)) / (1 + m * ∑ i ∈ ch t, sA ch m n (sub i t)) := by
  rw [sA, ← Finset.sum_div, mul_div_assoc]

private lemma sA_mem {ch : Tr → Finset ℕ} {m : ℝ} (hm : 0 ≤ m) (n : ℕ) (t : Tr) :
    0 ≤ sA ch m n t ∧ sA ch m n t ≤ 1 := by
  induction n generalizing t with
  | zero => simp [sA]
  | succ n ih =>
    have h : 0 ≤ m * ∑ i ∈ ch t, sA ch m n (sub i t) :=
      mul_nonneg hm (Finset.sum_nonneg fun i _ => (ih _).1)
    rw [sA_succ]
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩

private lemma arrow_gain {lam m q d G : ℝ} (hlam : 0 < lam) (hm : m * (1 + lam) = lam) (hm0 : 0 < m)
    (hq : 0 ≤ q) (hd : 1 + m * q ≤ d) (hG : 0 ≤ G) :
    lam * ((1 - q) * (1 / (d - m * q) * (G * d)) - G) ≤ -(G * m * q) := by
  have hmq := mul_nonneg hm0.le hq
  have hd1 : 0 < d - m * q := by linarith
  have h1 : (1 - q) * (1 / (d - m * q) * (G * d)) - G = -(G * q * ((d - m) / (d - m * q))) := by
    obtain ⟨D, hD⟩ : ∃ D, D = d - m * q := ⟨_, rfl⟩
    have hd' : d = D + m * q := by linarith
    rw [← hD] at hd1 ⊢
    rw [hd']
    have hd2 := hd1.ne'
    field_simp; ring
  have h2 : m ≤ lam * ((d - m) / (d - m * q)) := by
    rw [← mul_div_assoc, le_div_iff₀ hd1]
    have h3 : lam * m ≤ lam * m * d := le_mul_of_one_le_right (by positivity) (by linarith)
    nlinarith [mul_nonneg hm0.le hmq]
  rw [h1]
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hG hq)
  linarith

/-- **Lower bound without stars.** -/
private lemma sA_le_hitP {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 0 < n)
    (t : Tr) : ENNReal.ofReal (sA ch (lam / (1 + lam)) n t) ≤ hitP ch lam n t := by
  classical
  set m := lam / (1 + lam) with hmdef
  have hm0 : 0 < m := by positivity
  have hm : m * (1 + lam) = lam := by rw [hmdef]; field_simp
  set q : List ℕ → ℝ := atV (sA ch m) n t with hq
  have hq0 : ∀ v, 0 ≤ q v := fun v => (sA_mem hm0.le _ _).1
  set σ : Finset (List ℕ) → List ℕ → ℝ := fun B v =>
    ∑ i ∈ (ch (subAt v t)).filter fun i => v ++ [i] ∉ B, q (v ++ [i]) with hσ
  have hσ0 : ∀ B v, 0 ≤ σ B v := fun B v => Finset.sum_nonneg fun i _ => hq0 _
  have hden : ∀ B v, 1 ≤ 1 + m * σ B v := fun B v => by
    have := mul_nonneg hm0.le (hσ0 B v); linarith
  set w : Finset (List ℕ) → List ℕ → ℝ := fun B v =>
    if n ≤ v.length then 0 else 1 / (1 + m * σ B v) with hw
  have hw0 : ∀ B v, 0 ≤ w B v := fun B v => by
    simp only [hw]; split_ifs
    · exact le_rfl
    · have := hden B v; positivity
  have hw1 : ∀ B v, w B v ≤ 1 := fun B v => by
    simp only [hw]; split_ifs
    · exact zero_le_one
    · exact (div_le_one (by linarith [hden B v])).2 (hden B v)
  set g : St → ℝ := fun s => ∏ v ∈ s.1, w s.2 v with hg
  have hg0 : ∀ s, 0 ≤ g s := fun s => Finset.prod_nonneg fun v _ => hw0 _ _
  have hfull : ∀ (B : Finset (List ℕ)) v, v.length < n → (∀ i, v ++ [i] ∉ B) →
      w B v = 1 - q v := by
    intro B v hv hB
    have h1 : σ B v = ∑ i ∈ ch (subAt v t), q (v ++ [i]) := by
      simp only [hσ]; rw [Finset.filter_true_of_mem fun i _ => hB i]
    have h2 : q v = (m * σ B v) / (1 + m * σ B v) := by
      rw [h1]; simp only [hq, atV_snoc]; rw [atV_eq _ _ hv, sA_succ]
    have h3 := hden B v
    simp only [hw, not_le.2 hv, ite_false]
    rw [h2]; field_simp; ring
  have hmain := le_hitP hlam hn (ch := ch) (t := t) (g := g) hg0 ?_ ?_
  · refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) hmain
    have h1 := hfull {[]} [] (by simpa using hn) (by simp)
    simp only [hg, Finset.prod_singleton, h1]
    simp [hq, atV]
  · intro s _ _ hs; simp [hg, hs]
  · intro s hs _
    obtain ⟨hAB, hBV, hBp, hBn⟩ := hs
    have hG := hg0 s
    set S := clocks ch n t with hS
    have hsplit : gen ch lam n t g s = ∑ e ∈ S.toLeft, lam * (g (upd (.inl e) s) - g s) +
        ∑ v ∈ S.toRight, (g (upd (.inr v) s) - g s) := by
      rw [gen, ← hS, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
      simp [rate]
    have hinr : ∑ v ∈ S.toRight, (g (upd (.inr v) s) - g s) = ∑ v ∈ s.1, g s * m * σ s.2 v := by
      have hsub : s.1 ⊆ S.toRight := fun v hv => Finset.mem_toRight.2
        (inr_mem_clocks.2 ⟨(hBn v (hAB hv)).le, hBV v (hAB hv)⟩)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun v hv => ?_
        have h1 : g s = w s.2 v * ∏ u ∈ s.1.erase v, w s.2 u :=
          (Finset.mul_prod_erase s.1 _ hv).symm
        have h2 := hden s.2 v
        have hwv : w s.2 v = 1 / (1 + m * σ s.2 v) := by
          simp only [hw, not_le.2 (hBn v (hAB hv)), ite_false]
        rw [hwv] at h1
        have h3 : g (upd (.inr v) s) = g s * (1 + m * σ s.2 v) := by
          rw [h1]; simp only [hg, upd]; field_simp
        rw [h3]; ring
      · intro v _ hv
        simp [upd, Finset.erase_eq_of_notMem hv]
    have hinl : ∀ e ∈ S.toLeft, lam * (g (upd (.inl e) s) - g s) ≤
        -(if esrc e ∈ s.1 ∧ edst e ∉ s.2 then g s * m * q (edst e) else 0) := by
      intro e he
      by_cases h1 : esrc e ∈ s.1
      swap
      · simp [upd, h1]
      have hu : upd (.inl e) s = (insert (edst e) s.1, insert (edst e) s.2) := by simp [upd, h1]
      by_cases h2 : edst e ∈ s.2
      · simp only [h2, not_true, and_false, ite_false, neg_zero]
        rw [hu, Finset.insert_eq_of_mem h2]
        have : g (insert (edst e) s.1, s.2) ≤ g s := by
          by_cases h3 : edst e ∈ s.1
          · rw [Finset.insert_eq_of_mem h3]
          · simp only [hg]; rw [Finset.prod_insert h3]
            exact mul_le_of_le_one_left hG (hw1 _ _)
        nlinarith
      · simp only [h1, h2, not_false_iff, and_true, ite_true]
        obtain ⟨u, k, b⟩ := e
        have hmem := inl_mem_clocks.1 (Finset.mem_toLeft.1 he)
        cases b
        · simp only [esrc, edst, Bool.false_eq_true, ite_false] at h1 h2
          exact absurd (hBp _ _ (hAB h1)) h2
        simp only [esrc, edst, ite_true] at h1 h2 hu ⊢
        have hk : k ∈ (ch (subAt u t)).filter fun i => u ++ [i] ∉ s.2 :=
          Finset.mem_filter.2 ⟨(IsV_snoc.1 hmem.2).2, h2⟩
        have hcA : u ++ [k] ∉ s.1 := fun h => h2 (hAB h)
        have e1 : ∀ v ∈ s.1.erase u, w (insert (u ++ [k]) s.2) v = w s.2 v := by
          intro v hv
          have : σ (insert (u ++ [k]) s.2) v = σ s.2 v := by
            simp only [hσ]
            refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
            have : v ++ [i] ≠ u ++ [k] := fun h =>
              (Finset.mem_erase.1 hv).1 (List.append_inj_left' h rfl)
            simp [this]
          simp only [hw, this]
        have e2 : σ (insert (u ++ [k]) s.2) u = σ s.2 u - q (u ++ [k]) := by
          have h3 := Finset.add_sum_erase _ (fun i => q (u ++ [i])) hk
          have h4 : ((ch (subAt u t)).filter fun i => u ++ [i] ∉ insert (u ++ [k]) s.2) =
              ((ch (subAt u t)).filter fun i => u ++ [i] ∉ s.2).erase k := by
            ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_or,
              List.append_cancel_left_eq, List.cons.injEq, and_true]; tauto
          simp only [hσ] at h3 ⊢
          rw [h4]; linarith
        have e3 : w (insert (u ++ [k]) s.2) (u ++ [k]) = 1 - q (u ++ [k]) := by
          by_cases h3 : (u ++ [k]).length < n
          · refine hfull _ _ h3 fun i h => ?_
            rcases Finset.mem_insert.1 h with h | h
            · simpa using congrArg List.length h
            · exact h2 (hBp _ _ h)
          · have h4 : q (u ++ [k]) = 1 := by
              simp only [hq, atV]; rw [Nat.sub_eq_zero_of_le (not_lt.1 h3)]; rfl
            simp only [hw, not_lt.1 h3, ite_true, h4, sub_self]
        have hun : u.length < n := hBn u (hAB h1)
        have h5 := hden s.2 u
        have e4 : ∏ v ∈ s.1.erase u, w s.2 v = g s * (1 + m * σ s.2 u) := by
          have h6 : g s = w s.2 u * ∏ v ∈ s.1.erase u, w s.2 v :=
            (Finset.mul_prod_erase s.1 _ h1).symm
          have hwu : w s.2 u = 1 / (1 + m * σ s.2 u) := by
            simp only [hw, not_le.2 hun, ite_false]
          rw [hwu] at h6
          rw [h6]; field_simp
        have h7 : 1 + m * q (u ++ [k]) ≤ 1 + m * σ s.2 u := by
          have := Finset.single_le_sum (f := fun i => q (u ++ [i])) (fun i _ => hq0 _) hk
          have := mul_le_mul_of_nonneg_left this hm0.le
          simpa [hσ] using this
        have e5 : g (insert (u ++ [k]) s.1, insert (u ++ [k]) s.2) = (1 - q (u ++ [k])) *
            (1 / (1 + m * σ s.2 u - m * q (u ++ [k])) * (g s * (1 + m * σ s.2 u))) := by
          simp only [hg]
          rw [Finset.prod_insert hcA, e3, ← Finset.mul_prod_erase s.1 _ h1,
            Finset.prod_congr rfl e1]
          rw [e4]
          simp only [hw, not_le.2 hun, ite_false]
          rw [e2]
          congr 2
          ring
        rw [hu, e5]
        exact arrow_gain hlam hm hm0 (hq0 _) h7 hG
    have hsum : ∑ v ∈ s.1, g s * m * σ s.2 v ≤ ∑ e ∈ S.toLeft,
        (if esrc e ∈ s.1 ∧ edst e ∉ s.2 then g s * m * q (edst e) else 0) := by
      have h1 : ∑ v ∈ s.1, g s * m * σ s.2 v =
          ∑ p ∈ s.1.sigma fun v => (ch (subAt v t)).filter fun i => v ++ [i] ∉ s.2,
            g s * m * q (p.1 ++ [p.2]) := by
        rw [Finset.sum_sigma]; simp only [hσ, Finset.mul_sum]
      rw [h1, ← Finset.sum_filter]
      have hinj : ∀ p p' : (_ : List ℕ) × ℕ, ((p.1, p.2, true) : EdgeIdx) = (p'.1, p'.2, true) →
          p = p' := by
        rintro ⟨a, b⟩ ⟨c, d⟩ h
        simp only [Prod.mk.injEq, and_true] at h
        obtain ⟨rfl, rfl⟩ := h; rfl
      have h2 := Finset.sum_image (s := s.1.sigma fun v => (ch (subAt v t)).filter fun i =>
        v ++ [i] ∉ s.2) (g := fun p => ((p.1, p.2, true) : EdgeIdx))
        (f := fun e => g s * m * q (edst e)) (fun p _ p' _ h => hinj p p' h)
      simp only [edst, ite_true] at h2
      rw [← h2]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ =>
        mul_nonneg (mul_nonneg hG hm0.le) (hq0 _)
      · intro e he
        obtain ⟨⟨v, i⟩, hp, rfl⟩ := Finset.mem_image.1 he
        obtain ⟨hv, hi⟩ := Finset.mem_sigma.1 hp
        obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
        exact Finset.mem_filter.2 ⟨Finset.mem_toLeft.2 (inl_mem_clocks.2
          ⟨hBn v (hAB hv), IsV_snoc.2 ⟨hBV v (hAB hv), hi1⟩⟩), by simpa [esrc] using hv,
          by simpa [edst] using hi2⟩
    rw [hsplit, hinr]
    have := Finset.sum_le_sum hinl
    rw [Finset.sum_neg_distrib] at this
    linarith

/-! ### Lower bound with stars: functionals on the subtrees -/

/-- The state of the subtree of the child `i`. -/
private def resi (i : ℕ) (s : St) : St :=
  ((s.1.filter fun v => v.head? = some i).image List.tail,
    (s.2.filter fun v => v.head? = some i).image List.tail)

private lemma mem_image_tail {i : ℕ} {A : Finset (List ℕ)} {v : List ℕ} :
    v ∈ (A.filter fun v => v.head? = some i).image List.tail ↔ i :: v ∈ A := by
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨w, ⟨hw, h⟩, rfl⟩
    cases w with
    | nil => simp at h
    | cons k w => simp only [List.head?_cons, Option.some.injEq] at h; subst h; exact hw
  · exact fun h => ⟨i :: v, ⟨h, rfl⟩, rfl⟩

/-- Infect the root. -/
private def addR (s : St) : St := (insert [] s.1, insert [] s.2)

@[simp] private lemma mem_resi_fst {i : ℕ} {s : St} {v : List ℕ} :
    v ∈ (resi i s).1 ↔ i :: v ∈ s.1 := mem_image_tail

@[simp] private lemma mem_resi_snd {i : ℕ} {s : St} {v : List ℕ} :
    v ∈ (resi i s).2 ↔ i :: v ∈ s.2 := mem_image_tail

private lemma resi_root (i : ℕ) : resi i ({[]}, {[]}) = (∅, ∅) := by
  ext v <;> simp

private lemma resi_addR (i : ℕ) (s : St) : resi i (addR s) = resi i s := by
  ext v <;> simp [addR]

private lemma resi_upd_shc_self (i : ℕ) (c : Clk) (s : St) :
    resi i (upd (shc i c) s) = upd c (resi i s) := by
  rcases c with ⟨u, k, b⟩ | w
  · have h1 : esrc (i :: u, k, b) = i :: esrc (u, k, b) := by cases b <;> simp [esrc]
    have h2 : edst (i :: u, k, b) = i :: edst (u, k, b) := by cases b <;> simp [edst]
    simp only [shc, upd, h1, h2, mem_resi_fst]
    split_ifs
    · ext v <;> simp
    · rfl
  · ext v <;> simp [shc, upd]

private lemma resi_upd_shc_ne {i j : ℕ} (h : j ≠ i) (c : Clk) (s : St) :
    resi j (upd (shc i c) s) = resi j s := by
  rcases c with ⟨u, k, b⟩ | w
  · have h2 : edst (i :: u, k, b) = i :: edst (u, k, b) := by cases b <;> simp [edst]
    simp only [shc, upd, h2]
    split_ifs
    · ext v <;> simp [h]
    · rfl
  · ext v <;> simp [shc, upd, h]

private lemma nil_mem_upd_shc (i : ℕ) (c : Clk) (s : St) :
    ([] ∈ (upd (shc i c) s).1 ↔ [] ∈ s.1) ∧ ([] ∈ (upd (shc i c) s).2 ↔ [] ∈ s.2) := by
  rcases c with ⟨u, k, b⟩ | w
  · have h2 : edst (i :: u, k, b) = i :: edst (u, k, b) := by cases b <;> simp [edst]
    simp only [shc, upd, h2]
    split_ifs <;> simp
  · simp [shc, upd]

private lemma resi_upd_root (j : ℕ) (s : St) : resi j (upd (.inr []) s) = resi j s := by
  ext v <;> simp [upd]

private lemma upd_dn (i : ℕ) (s : St) :
    upd (dn i) s = if [] ∈ s.1 then (insert [i] s.1, insert [i] s.2) else s := by
  simp [upd, dn, esrc, edst]

private lemma upd_up (i : ℕ) (s : St) : upd (up i) s = if [i] ∈ s.1 then addR s else s := by
  simp [upd, up, esrc, edst, addR]

private lemma resi_upd_dn_self (i : ℕ) (s : St) :
    resi i (upd (dn i) s) = if [] ∈ s.1 then addR (resi i s) else resi i s := by
  rw [upd_dn]; split_ifs
  · ext v <;> simp [addR]
  · rfl

private lemma resi_upd_dn_ne {i j : ℕ} (h : j ≠ i) (s : St) :
    resi j (upd (dn i) s) = resi j s := by
  rw [upd_dn]; split_ifs
  · ext v <;> simp [h]
  · rfl

private lemma resi_upd_up (i j : ℕ) (s : St) : resi j (upd (up i) s) = resi j s := by
  rw [upd_up]; split_ifs
  · exact resi_addR _ _
  · rfl

private lemma nil_mem_upd_dn (i : ℕ) (s : St) :
    ([] ∈ (upd (dn i) s).1 ↔ [] ∈ s.1) ∧ ([] ∈ (upd (dn i) s).2 ↔ [] ∈ s.2) := by
  rw [upd_dn]; split_ifs <;> simp

private lemma Inv_resi {ch : Tr → Finset ℕ} {n : ℕ} {t : Tr} {s : St} (hs : Inv ch (n + 1) t s)
    (i : ℕ) : Inv ch n (sub i t) (resi i s) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v j hv => ?_, fun v hv => ?_⟩
  · exact mem_resi_snd.2 (h1 (mem_resi_fst.1 hv))
  · exact (h2 _ (mem_resi_snd.1 hv)).2
  · exact mem_resi_snd.2 (h3 (i :: v) j (mem_resi_snd.1 hv))
  · have := h4 _ (mem_resi_snd.1 hv); simpa using this

/-- The generator, split along the children of the root. -/
private lemma gen_succ (ch : Tr → Finset ℕ) (lam : ℝ) (n : ℕ) (t : Tr) (f : St → ℝ) (s : St) :
    gen ch lam (n + 1) t f s = (f (upd (.inr []) s) - f s) +
      ∑ i ∈ ch t, (lam * (f (upd (dn i) s) - f s) + lam * (f (upd (up i) s) - f s) +
        ∑ c ∈ clocks ch n (sub i t), rate lam c * (f (upd (shc i c) s) - f s)) := by
  rw [gen, sum_clocks_succ]
  have h : ∀ i c, rate lam (shc i c) = rate lam c := by intro i c; cases c <;> rfl
  simp only [h]
  simp [rate, dn, up]

/-- The generator of a function of the state of one subtree. -/
private lemma gen_resi {ch : Tr → Finset ℕ} {n : ℕ} {t : Tr} {j : ℕ} (hj : j ∈ ch t) (lam : ℝ)
    (F : St → ℝ) (s : St) : gen ch lam (n + 1) t (fun s => F (resi j s)) s =
      lam * (if [] ∈ s.1 then F (addR (resi j s)) - F (resi j s) else 0) +
        gen ch lam n (sub j t) F (resi j s) := by
  rw [gen_succ, Finset.sum_eq_single_of_mem j hj]
  · simp only [resi_upd_root, resi_upd_up, resi_upd_shc_self, resi_upd_dn_self, sub_self,
      mul_zero, zero_add, add_zero, gen]
    split_ifs <;> simp
  · intro i _ hij
    simp [resi_upd_up, resi_upd_shc_ne hij.symm, resi_upd_dn_ne hij.symm]

private lemma gen_mono {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {t : Tr}
    {f g : St → ℝ} {s : St}
    (h : ∀ c ∈ clocks ch n t, f (upd c s) - f s ≤ g (upd c s) - g s) :
    gen ch lam n t f s ≤ gen ch lam n t g s :=
  Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (h c hc) (rate_pos hlam c).le

private lemma clocks_succ_cases {ch : Tr → Finset ℕ} {n : ℕ} {t : Tr} {c : Clk}
    (hc : c ∈ clocks ch (n + 1) t) : c = .inr [] ∨ (∃ i ∈ ch t, c = dn i) ∨
      (∃ i ∈ ch t, c = up i) ∨ ∃ i ∈ ch t, ∃ c' ∈ clocks ch n (sub i t), c = shc i c' := by
  classical
  simp only [clocks, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at hc
  rcases hc with h | ⟨i, hi, h | h | ⟨c', hc', h⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨i, hi, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, c', hc', h.symm⟩))

/-- At most one subtree changes when a clock rings. -/
private lemma resi_upd_eq {ch : Tr → Finset ℕ} {n : ℕ} {t : Tr} {c : Clk}
    (hc : c ∈ clocks ch (n + 1) t) (s : St) : ∃ i, ∀ j, j ≠ i → resi j (upd c s) = resi j s := by
  rcases clocks_succ_cases hc with rfl | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, c', -, rfl⟩
  · exact ⟨0, fun j _ => resi_upd_root j s⟩
  · exact ⟨i, fun j h => resi_upd_dn_ne h s⟩
  · exact ⟨i, fun j _ => resi_upd_up i j s⟩
  · exact ⟨i, fun j h => resi_upd_shc_ne h c' s⟩

/-- A product of nonnegative functions of the states of different subtrees is superharmonic when
each factor is. -/
private lemma gen_prod_le {ch : Tr → Finset ℕ} {lam : ℝ} {n : ℕ} {t : Tr}
    {J : Finset ℕ} {F : ℕ → St → ℝ} (h0 : ∀ j ∈ J, ∀ s, 0 ≤ F j s) {s : St}
    (h : ∀ j ∈ J, gen ch lam (n + 1) t (fun s => F j (resi j s)) s ≤ 0) :
    gen ch lam (n + 1) t (fun s => ∏ j ∈ J, F j (resi j s)) s ≤ 0 := by
  classical
  have key : gen ch lam (n + 1) t (fun s => ∏ j ∈ J, F j (resi j s)) s =
      ∑ i ∈ J, (∏ j ∈ J.erase i, F j (resi j s)) *
        gen ch lam (n + 1) t (fun s => F i (resi i s)) s := by
    simp only [gen, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨i0, hi0⟩ := resi_upd_eq hc s
    by_cases hi : i0 ∈ J
    · rw [Finset.sum_eq_single_of_mem i0 hi]
      · rw [← Finset.mul_prod_erase J _ hi, ← Finset.mul_prod_erase J _ hi,
          Finset.prod_congr rfl fun j hj => by rw [hi0 j (Finset.ne_of_mem_erase hj)]]
        ring
      · intro j _ hj; rw [hi0 j hj]; ring
    · rw [Finset.prod_congr rfl fun j hj => by rw [hi0 j fun h => hi (h ▸ hj)], sub_self, mul_zero]
      refine (Finset.sum_eq_zero fun j hj => ?_).symm
      rw [hi0 j fun h => hi (h ▸ hj)]; ring
  rw [key]
  exact Finset.sum_nonpos fun i hi =>
    mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg fun j hj =>
      h0 j (Finset.mem_of_mem_erase hj) _) (h i hi)

/-! ### Lower bound with stars: stars and paths between stars -/

/-- `φ` witnesses that the process on the tree `t` reaches depth `n` with probability at least
`1 / 4`. -/
private structure SL (ch : Tr → Finset ℕ) (lam : ℝ) (n : ℕ) (t : Tr) (φ : St → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ φ s
  sup : ∀ s, Inv ch n t s → [] ∈ s.2 → gen ch lam n t φ s ≤ 0
  dead : ∀ s, Inv ch n t s → [] ∈ s.2 → s.1 = ∅ → 1 ≤ φ s
  init : φ ({[]}, {[]}) ≤ 3 / 4
  add : ∀ s, Inv ch n t s → [] ∈ s.2 → φ (addR s) ≤ φ s

/-- `a` and `b` witness the comparison potential at rate `p`: `a s = 0` serves as a persistent
success marker (e.g., already achieved at depth `0` or upon reaching a star). -/
private structure PP (ch : Tr → Finset ℕ) (lam : ℝ) (n : ℕ) (t : Tr) (p : ℝ) (a b : St → ℝ) :
    Prop where
  a1 : ∀ s, a s ≤ 1
  a0 : ∀ s, a s = 0 ∨ 1 / 2 + p / 2 ≤ a s
  amk : ∀ s c, a s = 0 → a (upd c s) = 0
  aadd0 : ∀ s, a s = 0 → a (addR s) = 0
  b0 : ∀ s, 0 ≤ b s
  agen : ∀ s, Inv ch n t s → a s ≠ 0 → gen ch lam n t a s ≤ if [] ∈ s.1 then -(2 * p) else 0
  bgen : ∀ s, Inv ch n t s → gen ch lam n t b s ≤ 0
  aadd : ∀ s, Inv ch n t s → a s ≠ 0 → [] ∉ s.1 → a (addR s) ≤ a s - p
  badd : ∀ s, Inv ch n t s → b (addR s) ≤ b s
  binit : b (∅, ∅) ≤ 3 / 4
  dead : ∀ s, Inv ch n t s → s.1 = ∅ → a s = 0 → 1 ≤ b s

private lemma SL_zero (ch : Tr → Finset ℕ) (lam : ℝ) (t : Tr) : SL ch lam 0 t fun _ => 0 where
  nonneg _ := le_rfl
  sup _ h h' := absurd (h.2.2.2 _ h') (by simp)
  dead _ h h' := absurd (h.2.2.2 _ h') (by simp)
  init := by norm_num
  add _ _ _ := le_rfl

private lemma SL.le_hitP {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 0 < n)
    {t : Tr} {φ : St → ℝ} (h : SL ch lam n t φ) : ENNReal.ofReal (1 / 4) ≤ hitP ch lam n t := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (TargetedImmunisationThresholdWanted.le_hitP hlam hn h.nonneg h.dead h.sup)
  have := h.init
  linarith

private lemma PP.mono {ch : Tr → Finset ℕ} {lam : ℝ} {n : ℕ} {t : Tr} {p p' : ℝ} {a b : St → ℝ}
    (h : PP ch lam n t p a b) (hp : p' ≤ p) : PP ch lam n t p' a b where
  a1 := h.a1
  a0 s := (h.a0 s).imp_right fun h => by linarith
  amk := h.amk
  aadd0 := h.aadd0
  b0 := h.b0
  agen s hs h0 := (h.agen s hs h0).trans (by split_ifs <;> linarith)
  bgen := h.bgen
  aadd s hs h0 h1 := (h.aadd s hs h0 h1).trans (by linarith)
  badd := h.badd
  binit := h.binit
  dead := h.dead

private lemma upd_snd_subset (c : Clk) (s : St) : s.2 ⊆ (upd c s).2 := by
  rcases c with e | w
  · simp only [upd]; split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
  · exact Finset.Subset.refl _

private lemma Inv_eq_empty {ch : Tr → Finset ℕ} {n : ℕ} {t : Tr} {s : St} (hs : Inv ch n t s)
    (h : [] ∉ s.2) : s = (∅, ∅) := by
  have h2 : ∀ v, v ∉ s.2 := by
    intro v
    induction v using List.reverseRecOn with
    | nil => exact h
    | append_singleton u i ih => exact fun h' => ih (hs.2.2.1 u i h')
  have h3 : s.2 = ∅ := Finset.eq_empty_of_forall_notMem h2
  have h4 : s.1 = ∅ := Finset.subset_empty.1 (h3 ▸ hs.1)
  exact Prod.ext h4 h3

open Classical in
/-- A star is reached at once from itself. -/
private lemma SL.toPP {ch : Tr → Finset ℕ} {lam : ℝ} {n : ℕ} {t : Tr} {φ : St → ℝ}
    (h : SL ch lam n t φ) : PP ch lam n t 1 (fun s => if [] ∈ s.2 then 0 else 1)
      (fun s => if [] ∈ s.2 then φ s else 3 / 4) where
  a1 s := by split_ifs <;> norm_num
  a0 s := by by_cases h : [] ∈ s.2 <;> simp [h]; norm_num
  amk s c h0 := by
    have : [] ∈ s.2 := by by_contra h; simp [h] at h0
    simp [upd_snd_subset c s this]
  aadd0 s _ := by simp [addR]
  b0 s := by split_ifs; exacts [h.nonneg s, by norm_num]
  agen s hs h0 := by
    have h1 : [] ∉ s.2 := fun h => by simp [h] at h0
    have h2 := Inv_eq_empty hs h1
    subst h2
    rw [ite_eq_right (by simp)]
    refine Finset.sum_nonpos fun c _ => le_of_eq ?_
    have : upd c (∅, ∅) = (∅, ∅) := by rcases c with e | w <;> simp [upd]
    rw [this, sub_self, mul_zero]
  bgen s hs := by
    by_cases h1 : [] ∈ s.2
    · refine le_of_eq_of_le ?_ (h.sup s hs h1)
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [h1, upd_snd_subset c s h1]
    · have h2 := Inv_eq_empty hs h1
      subst h2
      refine Finset.sum_nonpos fun c _ => le_of_eq ?_
      have : upd c (∅, ∅) = (∅, ∅) := by rcases c with e | w <;> simp [upd]
      rw [this, sub_self, mul_zero]
  aadd s _ h0 _ := by
    have h1 : [] ∉ s.2 := fun h => by simp [h] at h0
    simp [addR, h1]
  badd s hs := by
    by_cases h1 : [] ∈ s.2
    · simpa [addR, h1] using h.add s hs h1
    · have h2 := Inv_eq_empty hs h1
      subst h2
      simpa [addR] using h.init
  binit := by simp
  dead s hs h1 h0 := by
    have h2 : [] ∈ s.2 := by by_contra h; simp [h] at h0
    simpa [h2] using h.dead s hs h2 h1

private lemma PP.resi_zero {ch : Tr → Finset ℕ} {lam : ℝ} {n : ℕ} {t : Tr} {p : ℝ} {a b : St → ℝ}
    (h : PP ch lam n t p a b) (j : ℕ) (c : Clk) {s : St} (h1 : a (resi j s) = 0) :
    a (resi j (upd c s)) = 0 := by
  rcases c with ⟨u, k, b⟩ | w
  · rcases u with _ | ⟨i, u⟩
    · cases b
      · change a (resi j (upd (up k) s)) = 0
        rw [resi_upd_up]; exact h1
      · change a (resi j (upd (dn k) s)) = 0
        by_cases hk : j = k
        · subst hk; rw [resi_upd_dn_self]; split_ifs
          · exact h.aadd0 _ h1
          · exact h1
        · rw [resi_upd_dn_ne hk]; exact h1
    · change a (resi j (upd (shc i (.inl (u, k, b))) s)) = 0
      by_cases hk : j = i
      · subst hk; rw [resi_upd_shc_self]; exact h.amk _ _ h1
      · rw [resi_upd_shc_ne hk]; exact h1
  · rcases w with _ | ⟨i, w⟩
    · rw [resi_upd_root]; exact h1
    · change a (resi j (upd (shc i (.inr w)) s)) = 0
      by_cases hk : j = i
      · subst hk; rw [resi_upd_shc_self]; exact h.amk _ _ h1
      · rw [resi_upd_shc_ne hk]; exact h1

open Classical in
/-- Paths to a star can be extended by one vertex. -/
private lemma PP.step {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) {n : ℕ}
    {t : Tr} {j : ℕ} (hj : j ∈ ch t) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {a b : St → ℝ}
    (h : PP ch lam n (sub j t) p a b) : PP ch lam (n + 1) t (lam / 8 * p)
      (fun s => a (resi j s) * if [] ∈ s.1 then 1 - lam * p / 4 else 1)
      (fun s => b (resi j s)) := by
  have hlp : 0 < lam * p := mul_pos hlam hp
  have hlp1 : lam * p ≤ p := mul_le_of_le_one_left hp.le hlam1
  have ha0 : ∀ s, 0 ≤ a s := fun s => (h.a0 s).elim (fun h => h.ge) fun h => by linarith
  have hG : ∀ s : St, 0 < (if [] ∈ s.1 then 1 - lam * p / 4 else 1) ∧
      (if [] ∈ s.1 then 1 - lam * p / 4 else 1) ≤ (1 : ℝ) := fun s => by
    split_ifs <;> constructor <;> linarith
  have hz : ∀ s : St, a (resi j s) * (if [] ∈ s.1 then 1 - lam * p / 4 else 1) = 0 →
      a (resi j s) = 0 := fun s h => (mul_eq_zero.1 h).resolve_right (hG s).1.ne'
  refine ⟨fun s => ?_, fun s => ?_, fun s c h0 => ?_, fun s h0 => ?_, fun s => h.b0 _,
    fun s hs h0 => ?_, fun s hs => ?_, fun s hs h0 h1 => ?_, fun s hs => ?_, ?_,
    fun s hs h1 h0 => ?_⟩
  · exact (mul_le_of_le_one_left (hG s).1.le (h.a1 _)).trans (hG s).2
  · rcases h.a0 (resi j s) with h1 | h1
    · left; rw [h1, zero_mul]
    · right
      split_ifs
      · nlinarith [h.a1 (resi j s)]
      · nlinarith
  · have h1 := hz s h0
    have h2 : a (resi j (upd c s)) = 0 := by
      exact h.resi_zero j c h1
    rw [h2, zero_mul]
  · rw [resi_addR, hz s h0, zero_mul]
  · -- the drift of the first functional
    have h1 : a (resi j s) ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hI := Inv_resi hs j
    have hlow := (h.a0 (resi j s)).resolve_left h1
    set G : ℝ := if [] ∈ s.1 then 1 - lam * p / 4 else 1 with hGdef
    have hle : gen ch lam (n + 1) t
        (fun s => a (resi j s) * if [] ∈ s.1 then 1 - lam * p / 4 else 1) s ≤
        gen ch lam (n + 1) t (fun s => G * a (resi j s)) s +
          (if [] ∈ s.1 then lam * p / 4 * a (resi j s) else 0) := by
      have e : ∀ c ∈ clocks ch (n + 1) t, rate lam c *
          ((a (resi j (upd c s)) * if [] ∈ (upd c s).1 then 1 - lam * p / 4 else 1) -
            (a (resi j s) * if [] ∈ s.1 then 1 - lam * p / 4 else 1)) ≤
          rate lam c * (G * a (resi j (upd c s)) - G * a (resi j s)) +
            if c = .inr [] then (if [] ∈ s.1 then lam * p / 4 * a (resi j s) else 0) else 0 := by
        intro c hc
        have hr := rate_pos hlam c
        have ha := ha0 (resi j s)
        rcases clocks_succ_cases hc with rfl | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, c', -, rfl⟩
        · rw [resi_upd_root]
          have : [] ∉ (upd (.inr []) s).1 := by simp [upd]
          simp only [this, ite_false, ite_true, rate, hGdef]
          split_ifs <;> nlinarith
        · simp only [(nil_mem_upd_dn i s).1, ← hGdef]
          rw [ite_eq_right (by simp [dn])]
          exact le_of_eq (by ring)
        · rw [resi_upd_up, ite_eq_right (show ¬ up i = .inr [] by simp [up]), upd_up]
          simp only [← hGdef]
          have h3 : (if [] ∈ (if [i] ∈ s.1 then addR s else s).1 then 1 - lam * p / 4 else 1) ≤
              G := by
            by_cases h4 : [i] ∈ s.1
            · simp only [h4, ite_true, addR, Finset.mem_insert_self, hGdef]
              split_ifs <;> linarith
            · simp only [h4, ite_false]; exact le_rfl
          have h4 := mul_le_mul_of_nonneg_left h3 ha
          have h5 : (a (resi j s) * if [] ∈ (if [i] ∈ s.1 then addR s else s).1 then
              1 - lam * p / 4 else 1) - a (resi j s) * G ≤ 0 := by linarith
          have h6 := mul_nonpos_of_nonneg_of_nonpos hr.le h5
          linarith
        · simp only [(nil_mem_upd_shc i c' s).1, ← hGdef]
          rw [ite_eq_right (by rcases c' with ⟨u, k, b⟩ | w <;> simp [shc])]
          exact le_of_eq (by ring)
      refine (Finset.sum_le_sum e).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' , ite_eq_left (root_mem_clocks _ _ _)]
      exact le_rfl
    refine hle.trans ?_
    rw [gen_const_mul, gen_resi hj]
    have h2 := h.agen _ hI h1
    have h3 := h.a1 (resi j s)
    by_cases hr : [] ∈ s.1
    · have hG' : G = 1 - lam * p / 4 := by simp [hGdef, hr]
      simp only [hr, ite_true]
      have hG1 : 3 / 4 ≤ G := by rw [hG']; linarith
      have h7 : lam * p / 4 * a (resi j s) ≤ lam * p / 4 :=
        mul_le_of_le_one_right (by positivity) h3
      by_cases hr' : [] ∈ (resi j s).1
      · rw [ite_eq_left hr'] at h2
        have h4 : a (addR (resi j s)) - a (resi j s) ≤ 0 := by
          have : (addR (resi j s)).1 = (resi j s).1 ∧ (addR (resi j s)).2 = (resi j s).2 := by
            simp only [addR]
            exact ⟨Finset.insert_eq_of_mem hr', Finset.insert_eq_of_mem (hI.1 hr')⟩
          rw [Prod.ext this.1 this.2, sub_self]
        have h5 : lam * (a (addR (resi j s)) - a (resi j s)) + gen ch lam n (sub j t) a (resi j s) ≤
            -(2 * p) := by nlinarith
        have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ G)
        nlinarith
      · rw [ite_eq_right hr'] at h2
        have h4 := h.aadd _ hI h1 hr'
        have h5 : lam * (a (addR (resi j s)) - a (resi j s)) + gen ch lam n (sub j t) a (resi j s) ≤
            -(lam * p) := by nlinarith
        have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ G)
        nlinarith
    · have hG' : G = 1 := by simp [hGdef, hr]
      simp only [hr, ite_false, mul_zero, zero_add, add_zero, hG', one_mul]
      refine h2.trans ?_
      split_ifs <;> linarith
  · rw [gen_resi hj]
    have hI := Inv_resi hs j
    have h1 := h.bgen _ hI
    have h2 := h.badd _ hI
    split_ifs <;> nlinarith
  · have h2 : a (resi j s) ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hlow := (h.a0 (resi j s)).resolve_left h2
    rw [resi_addR]
    simp only [h1, ite_false, addR, Finset.mem_insert_self, ite_true, mul_one]
    nlinarith
  · rw [resi_addR]
  · have : resi j (∅, ∅) = (∅, ∅) := by ext v <;> simp
    rw [this]; exact h.binit
  · exact h.dead _ (Inv_resi hs j) (by ext v; simp [h1]) (hz s h0)

/-! ### Lower bound with stars: one star -/

open Classical in
/-- The number of infected children of the root. -/
private noncomputable def infc (ch : Tr → Finset ℕ) (t : Tr) (s : St) : ℕ :=
  ((ch t).filter fun i => [i] ∈ s.1).card

open Classical in
/-- The functional of a star. -/
private noncomputable def hS (ch : Tr → Finset ℕ) (lam : ℝ) (t : Tr) (s : St) : ℝ :=
  (if [] ∈ s.1 then 1 else 2) * ((1 + lam / 2)⁻¹) ^ infc ch t s

private lemma star_decay {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) {k N : ℕ}
    (hN : 12 ≤ lam ^ 2 * N) (hkN : k ≤ N) : ((1 + lam / 2)⁻¹) ^ k *
      (1 + k * (lam / 2) - lam * ((N - k) * ((lam / 2) * (1 + lam / 2)⁻¹))) ≤
      3 * Real.exp (-(lam ^ 2 * N / 36)) := by
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hq : 0 < (1 + lam / 2)⁻¹ := by positivity
  have hq2 : 2 / 3 ≤ (1 + lam / 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by linarith)]; norm_num; linarith
  have hE := Real.exp_pos (-(lam ^ 2 * N / 36))
  by_cases hk : (k : ℝ) ≤ lam * N / 6
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq.le _) ?_) (by positivity)
    have h1 : (N : ℝ) / 2 ≤ N - k := by nlinarith
    have h2 : lam / 3 ≤ lam / 2 * (1 + lam / 2)⁻¹ := by nlinarith
    have h3 : (N : ℝ) / 2 * (lam / 3) ≤ (N - k) * ((lam / 2) * (1 + lam / 2)⁻¹) :=
      mul_le_mul h1 h2 (by positivity) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 hlam.le
    have h5 : (k : ℝ) * (lam / 2) ≤ lam * N / 6 * (lam / 2) :=
      mul_le_mul_of_nonneg_right hk (by linarith)
    nlinarith
  · have hk := not_le.1 hk
    have h0 : 0 ≤ lam * ((N - k) * ((lam / 2) * (1 + lam / 2)⁻¹)) :=
      mul_nonneg hlam.le (mul_nonneg (by linarith) (by positivity))
    set u : ℝ := k * (lam / 2) with hu
    have hu0 : 0 ≤ u := by positivity
    have h1 : ((1 + lam / 2)⁻¹) ^ k ≤ Real.exp (-(2 * u / 3)) := by
      have e1 : (1 + lam / 2)⁻¹ ≤ Real.exp (-(lam / 3)) := by
        rw [Real.exp_neg]
        refine inv_anti₀ (Real.exp_pos _) ?_
        have := Real.exp_bound_div_one_sub_of_interval (x := lam / 3) (by positivity) (by linarith)
        refine this.trans ?_
        rw [div_le_iff₀ (by linarith)]; nlinarith
      calc _ ≤ Real.exp (-(lam / 3)) ^ k := pow_le_pow_left₀ hq.le e1 _
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; rw [hu]; ring
    have h2 : 1 + u ≤ 3 * Real.exp (u / 3) := by have := Real.add_one_le_exp (u / 3); linarith
    calc _ ≤ Real.exp (-(2 * u / 3)) * (3 * Real.exp (u / 3)) :=
          mul_le_mul_of_nonneg h1 (by linarith) (pow_nonneg hq.le _) (by positivity)
      _ = 3 * Real.exp (-(u / 3)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          rw [hu]; nlinarith

private lemma hS_nonneg {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 < lam) (t : Tr) (s : St) :
    0 ≤ hS ch lam t s := by unfold hS; split_ifs <;> positivity

private lemma infc_resi (ch : Tr → Finset ℕ) (t : Tr) {s s' : St}
    (h : ∀ i ∈ ch t, [] ∈ (resi i s').1 ↔ [] ∈ (resi i s).1) : infc ch t s' = infc ch t s := by
  unfold infc
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  simpa using h i hi

open Classical in
/-- The drift of the functional of a star. -/
private lemma gen_hS_le {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) {n : ℕ}
    {t : Tr} (hN : 12 ≤ lam ^ 2 * (ch t).card) (s : St) : gen ch lam (n + 1) t (hS ch lam t) s ≤
      if [] ∈ s.1 then 3 * Real.exp (-(lam ^ 2 * (ch t).card / 36)) else 0 := by
  set θ : ℝ := (1 + lam / 2)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hθ2 : θ * (1 + lam / 2) = 1 := inv_mul_cancel₀ (by positivity)
  set X : ℝ := if [] ∈ s.1 then 1 else 2 with hX
  have hX0 : 0 < X := by rw [hX]; split_ifs <;> norm_num
  set k := infc ch t s with hk
  have hH : hS ch lam t s = X * θ ^ k := rfl
  have hkN : k ≤ (ch t).card := Finset.card_filter_le _ _
  have hroot : hS ch lam t (upd (.inr []) s) - hS ch lam t s = if [] ∈ s.1 then θ ^ k else 0 := by
    have h1 : infc ch t (upd (.inr []) s) = k := infc_resi ch t fun i _ => by rw [resi_upd_root]
    have h2 : [] ∉ (upd (.inr []) s).1 := by simp [upd]
    simp only [hS, h1, h2, ite_false, ← hθ, ← hk]
    split_ifs <;> ring
  have hchild : ∀ i ∈ ch t, lam * (hS ch lam t (upd (dn i) s) - hS ch lam t s) +
      lam * (hS ch lam t (upd (up i) s) - hS ch lam t s) +
      ∑ c ∈ clocks ch n (sub i t), rate lam c * (hS ch lam t (upd (shc i c) s) - hS ch lam t s) ≤
      if [i] ∈ s.1 then (if [] ∈ s.1 then θ ^ k * (lam / 2) else 0)
        else (if [] ∈ s.1 then -(lam * (θ ^ k * (lam / 2 * θ))) else 0) := by
    intro i hi
    have hdn : hS ch lam t (upd (dn i) s) - hS ch lam t s =
        if [i] ∈ s.1 then 0 else if [] ∈ s.1 then -(θ ^ k * (lam / 2 * θ)) else 0 := by
      by_cases hr : [] ∈ s.1
      · by_cases hi1 : [i] ∈ s.1
        · have : infc ch t (upd (dn i) s) = k := infc_resi ch t fun j _ => by
            by_cases hj : j = i
            · subst hj; rw [resi_upd_dn_self]; simp [hr, addR, hi1]
            · rw [resi_upd_dn_ne hj]
          simp [hS, this, (nil_mem_upd_dn i s).1, ← hk, hi1]
        · have : infc ch t (upd (dn i) s) = k + 1 := by
            rw [hk, infc, infc]
            have e : ((ch t).filter fun j => [j] ∈ (upd (dn i) s).1) =
                insert i ((ch t).filter fun j => [j] ∈ s.1) := by
              ext j; simp only [upd_dn, hr, ite_true, Finset.mem_filter, Finset.mem_insert,
                List.cons.injEq, and_true]
              constructor
              · rintro ⟨h1, h2 | h2⟩
                · exact Or.inl h2
                · exact Or.inr ⟨h1, h2⟩
              · rintro (rfl | ⟨h1, h2⟩)
                · exact ⟨hi, Or.inl rfl⟩
                · exact ⟨h1, Or.inr h2⟩
            rw [e, Finset.card_insert_of_notMem (by simp [hi1])]
          simp only [hS, this, (nil_mem_upd_dn i s).1, hr, ite_true, hi1, ite_false, ← hk, ← hθ]
          rw [pow_succ]
          linear_combination θ ^ k * hθ2
      · have : upd (dn i) s = s := by rw [upd_dn, ite_eq_right hr]
        rw [this]; simp [hr]
    have hup : hS ch lam t (upd (up i) s) - hS ch lam t s =
        if [i] ∈ s.1 then (if [] ∈ s.1 then 0 else -θ ^ k) else 0 := by
      by_cases hi1 : [i] ∈ s.1
      · have : infc ch t (upd (up i) s) = k := infc_resi ch t fun j _ => by rw [resi_upd_up]
        have h2 : [] ∈ (upd (up i) s).1 := by rw [upd_up, ite_eq_left hi1]; simp [addR]
        simp only [hS, this, h2, ite_true, hi1, ← hk, ← hθ]
        split_ifs <;> ring
      · rw [upd_up, ite_eq_right hi1]; simp [hi1]
    have hsub : ∑ c ∈ clocks ch n (sub i t), rate lam c *
        (hS ch lam t (upd (shc i c) s) - hS ch lam t s) ≤
        if [i] ∈ s.1 then X * θ ^ k * (lam / 2) else 0 := by
      have e : ∀ c ∈ clocks ch n (sub i t), rate lam c *
          (hS ch lam t (upd (shc i c) s) - hS ch lam t s) ≤
          if c = .inr [] then (if [i] ∈ s.1 then X * θ ^ k * (lam / 2) else 0) else 0 := by
        intro c _
        have h1 : (if [] ∈ (upd (shc i c) s).1 then (1 : ℝ) else 2) = X := by
          simp only [(nil_mem_upd_shc i c s).1, hX]
        by_cases hc : c = .inr []
        · subst hc
          rw [ite_eq_left rfl]
          by_cases hi1 : [i] ∈ s.1
          · have h2 : k = infc ch t (upd (shc i (.inr [])) s) + 1 := by
              rw [hk, infc, infc]
              have e : ((ch t).filter fun j => [j] ∈ (upd (shc i (.inr [])) s).1) =
                  ((ch t).filter fun j => [j] ∈ s.1).erase i := by
                ext j; simp only [upd, shc, Finset.mem_filter, Finset.mem_erase, ne_eq,
                  List.cons.injEq, and_true]; tauto
              rw [e, Finset.card_erase_add_one (by simp [hi, hi1])]
            simp only [hS, h1, hi1, ite_true, rate, one_mul, ← hk, ← hθ]
            rw [h2, pow_succ]
            have h3 : 0 ≤ X * θ ^ infc ch t (upd (shc i (.inr [])) s) := by positivity
            refine le_of_eq ?_
            linear_combination (-(X * θ ^ infc ch t (upd (shc i (.inr [])) s))) * hθ2
          · have : upd (shc i (.inr [])) s = s := by simp [upd, shc, hi1]
            rw [this]; simp [hi1]
        · rw [ite_eq_right hc]
          have h2 : k ≤ infc ch t (upd (shc i c) s) := by
            rw [hk, infc, infc]
            refine Finset.card_le_card fun j hj => ?_
            obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hj
            refine Finset.mem_filter.2 ⟨h3, ?_⟩
            rcases c with ⟨u, l, b⟩ | w
            · simp only [upd, shc]; split_ifs
              · exact Finset.mem_insert_of_mem h4
              · exact h4
            · simp only [upd, shc, Finset.mem_erase]
              refine ⟨fun h => hc ?_, h4⟩
              simp only [List.cons.injEq] at h
              rw [← h.2]
          simp only [hS, h1, ← hk, ← hθ]
          have h5 : θ ^ infc ch t (upd (shc i c) s) ≤ θ ^ k := pow_le_pow_of_le_one hθ0.le hθ1 h2
          refine mul_nonpos_of_nonneg_of_nonpos (rate_pos hlam c).le ?_
          rw [← hX]
          nlinarith
      refine (Finset.sum_le_sum e).trans ?_
      rw [Finset.sum_ite_eq', ite_eq_left (root_mem_clocks _ _ _)]
    rw [hdn, hup]
    refine (add_le_add le_rfl hsub).trans ?_
    simp only [hX]
    split_ifs <;> nlinarith
  rw [gen_succ, hroot]
  refine (add_le_add le_rfl (Finset.sum_le_sum hchild)).trans ?_
  by_cases hr : [] ∈ s.1
  · simp only [hr, ite_true]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : ((ch t).filter fun i => [i] ∈ s.1).card = k := rfl
    have h2 : (((ch t).filter fun i => [i] ∉ s.1).card : ℝ) = (ch t).card - k := by
      have := Finset.card_filter_add_card_filter_not (s := ch t) (fun i => [i] ∈ s.1)
      rw [← h1, ← this]; push_cast; ring
    rw [h1, h2]
    refine le_trans (le_of_eq ?_) (star_decay hlam hlam1 hN hkN)
    ring
  · simp [hr]

open Classical in
/-- **A star with eight paths to other stars.** -/
private lemma SL.star {ch : Tr → Finset ℕ} {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) {n : ℕ}
    {t : Tr} {J : Finset ℕ} (hJ : J ⊆ ch t) (hJ8 : J.card = 8) {p : ℝ} (hp : 0 < p)
    {a b : ℕ → St → ℝ}
    (h : ∀ j ∈ J, PP ch lam n (sub j t) p (a j) (b j)) (hN : 12 ≤ lam ^ 2 * (ch t).card)
    (hε : 96 * Real.exp (-(lam ^ 2 * (ch t).card / 36)) ≤ lam * p) :
    ∃ φ, SL ch lam (n + 1) t φ := by
  have hlp : 0 < lam * p := mul_pos hlam hp
  have hS0 := hS_nonneg (ch := ch) hlam t
  set U : St → Prop := fun s => ∃ j ∈ J, a j (resi j s) ≠ 0 with hU
  have ha0 : ∀ j ∈ J, ∀ s, 0 ≤ a j (resi j s) := fun j hj s =>
    ((h j hj).a0 (resi j s)).elim (fun h => h.ge) fun h => by linarith
  have hUu : ∀ s c, U (upd c s) → U s := by
    rintro s c ⟨j, hj, h1⟩
    exact ⟨j, hj, fun h2 => h1 ((h j hj).resi_zero j c h2)⟩
  set f1 : St → ℝ := fun s => if U s then hS ch lam t s / 2 else 0 with hf1
  set f2 : St → ℝ := fun s => ∑ j ∈ J, (1 / 64) * a j (resi j s) with hf2
  set f3 : St → ℝ := fun s => ∏ j ∈ J, b j (resi j s) with hf3
  have h10 : ∀ s, 0 ≤ f1 s := fun s => by
    simp only [hf1]; split_ifs
    · have := hS0 s; positivity
    · exact le_rfl
  have h20 : ∀ s, 0 ≤ f2 s := fun s => Finset.sum_nonneg fun j hj =>
    mul_nonneg (by norm_num) (ha0 j hj s)
  have h30 : ∀ s, 0 ≤ f3 s := fun s => Finset.prod_nonneg fun j hj => (h j hj).b0 _
  refine ⟨fun s => f1 s + f2 s + f3 s, fun s => add_nonneg (add_nonneg (h10 s) (h20 s)) (h30 s),
    fun s hs hr => ?_, fun s hs hr hd => ?_, ?_, fun s hs hr => ?_⟩
  · -- the drift
    rw [gen_add ch lam (n + 1) t (fun s => f1 s + f2 s) f3, gen_add ch lam (n + 1) t f1 f2]
    have g3 : gen ch lam (n + 1) t f3 s ≤ 0 := by
      refine gen_prod_le (fun j hj => (h j hj).b0) fun j hj => ?_
      rw [gen_resi (hJ hj)]
      have hI := Inv_resi hs j
      have h1 := (h j hj).bgen _ hI
      have h2 := (h j hj).badd _ hI
      split_ifs <;> nlinarith
    have g2 : gen ch lam (n + 1) t f2 s ≤ ∑ j ∈ J, (1 / 64) *
        (if a j (resi j s) ≠ 0 ∧ [] ∈ s.1 then -(lam * p) else 0) := by
      rw [hf2, gen_sum_mul]
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by norm_num)
      by_cases h1 : a j (resi j s) = 0
      · rw [ite_eq_right fun h => h.1 h1]
        refine Finset.sum_nonpos fun c _ => le_of_eq ?_
        change rate lam c * (a j (resi j (upd c s)) - a j (resi j s)) = 0
        rw [h1, (h j hj).resi_zero j c h1, sub_self, mul_zero]
      · rw [gen_resi (hJ hj)]
        have hI := Inv_resi hs j
        have h2 := (h j hj).agen _ hI h1
        by_cases hr1 : [] ∈ s.1
        · rw [ite_eq_left hr1, ite_eq_left ⟨h1, hr1⟩]
          by_cases hr2 : [] ∈ (resi j s).1
          · rw [ite_eq_left hr2] at h2
            have h3 : addR (resi j s) = resi j s := Prod.ext (Finset.insert_eq_of_mem hr2)
              (Finset.insert_eq_of_mem (hI.1 hr2))
            rw [h3, sub_self]
            nlinarith
          · rw [ite_eq_right hr2] at h2
            have h3 := (h j hj).aadd _ hI h1 hr2
            nlinarith
        · rw [ite_eq_right hr1, ite_eq_right fun h => hr1 h.2]
          have : gen ch lam n (sub j t) (a j) (resi j s) ≤ 0 := h2.trans (by split_ifs <;> linarith)
          linarith
    have g1 : gen ch lam (n + 1) t f1 s ≤ if U s ∧ [] ∈ s.1 then
        3 / 2 * Real.exp (-(lam ^ 2 * (ch t).card / 36)) else 0 := by
      by_cases hUs : U s
      · have h1 : gen ch lam (n + 1) t f1 s ≤
            gen ch lam (n + 1) t (fun s => 1 / 2 * hS ch lam t s) s := by
          refine gen_mono hlam fun c _ => ?_
          have h2 : f1 s = hS ch lam t s / 2 := ite_eq_left hUs
          have h3 : f1 (upd c s) ≤ hS ch lam t (upd c s) / 2 := by
            have := hS0 (upd c s)
            simp only [hf1]; split_ifs <;> linarith
          linarith
        refine h1.trans ?_
        rw [gen_const_mul]
        have h2 := gen_hS_le hlam hlam1 (n := n) hN s
        by_cases hr1 : [] ∈ s.1
        · rw [ite_eq_left hr1] at h2; rw [ite_eq_left ⟨hUs, hr1⟩]; linarith
        · rw [ite_eq_right hr1] at h2; rw [ite_eq_right fun h => hr1 h.2]; linarith
      · rw [ite_eq_right fun h => hUs h.1]
        refine Finset.sum_nonpos fun c _ => le_of_eq ?_
        have h2 : f1 s = 0 := ite_eq_right hUs
        have h3 : f1 (upd c s) = 0 := ite_eq_right fun h => hUs (hUu s c h)
        rw [h2, h3, sub_self, mul_zero]
    have key : ∑ j ∈ J, (1 / 64) * (if a j (resi j s) ≠ 0 ∧ [] ∈ s.1 then -(lam * p) else 0) ≤
        if U s ∧ [] ∈ s.1 then -(lam * p) / 64 else 0 := by
      split_ifs with h1
      · obtain ⟨⟨j, hj, h2⟩, h3⟩ := h1
        have h4 : ∀ i ∈ J,
            (1 / 64 : ℝ) * (if a i (resi i s) ≠ 0 ∧ [] ∈ s.1 then -(lam * p) else 0) ≤
            if i = j then -(lam * p) / 64 else 0 := by
          intro i _
          by_cases hij : i = j
          · subst hij; rw [ite_eq_left ⟨h2, h3⟩, ite_eq_left rfl]; linarith
          · rw [ite_eq_right hij]; split_ifs <;> linarith
        refine (Finset.sum_le_sum h4).trans ?_
        rw [Finset.sum_ite_eq', ite_eq_left hj]
      · exact Finset.sum_nonpos fun i _ => by split_ifs <;> linarith
    have g12 := add_le_add g1 (g2.trans key)
    split_ifs at g12 <;> linarith
  · -- extinction
    have hs1 := h10 s
    have hs2 := h20 s
    have hs3 := h30 s
    by_cases hUs : U s
    · have h1 : f1 s = 1 := by
        have : infc ch t s = 0 := by simp [infc, hd]
        simp only [hf1, ite_eq_left hUs, hS, this, hd]; norm_num
      change 1 ≤ f1 s + f2 s + f3 s
      linarith
    · have h1 : 1 ≤ f3 s := by
        rw [← Finset.prod_const_one (s := J)]
        refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j hj => ?_
        refine (h j hj).dead _ (Inv_resi hs j) (by ext v; simp [hd]) ?_
        by_contra h2
        exact hUs ⟨j, hj, h2⟩
      change 1 ≤ f1 s + f2 s + f3 s
      linarith
  · -- the initial state
    have h1 : f1 ({[]}, {[]}) ≤ 1 / 2 := by
      have : hS ch lam t ({[]}, {[]}) ≤ 1 := by
        simp only [hS, Finset.mem_singleton, ite_true, one_mul]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
      simp only [hf1]; split_ifs <;> linarith
    have h2 : f2 ({[]}, {[]}) ≤ 1 / 8 := by
      have : f2 ({[]}, {[]}) ≤ ∑ j ∈ J, (1 / 64 : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have := (h j hj).a1 (resi j ({[]}, {[]}))
        linarith
      refine this.trans ?_
      rw [Finset.sum_const, hJ8]; norm_num
    have h3 : f3 ({[]}, {[]}) ≤ (3 / 4) ^ 8 := by
      rw [← hJ8, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun j hj => (h j hj).b0 _) fun j hj => ?_
      rw [resi_root]; exact (h j hj).binit
    have h4 : ((3 : ℝ) / 4) ^ 8 ≤ 1 / 8 := by norm_num
    change f1 _ + f2 _ + f3 _ ≤ 3 / 4
    linarith
  · -- a new infection of the root
    have h1 : U (addR s) ↔ U s := by simp only [hU, resi_addR]
    have h2 : hS ch lam t (addR s) ≤ hS ch lam t s := by
      have h3 : infc ch t (addR s) = infc ch t s := infc_resi ch t fun i _ => by rw [resi_addR]
      have h4 : 0 ≤ ((1 + lam / 2)⁻¹) ^ infc ch t s := by positivity
      have h5 : [] ∈ (addR s).1 := Finset.mem_insert_self _ _
      simp only [hS, h3, h5, ite_true]
      generalize ((1 + lam / 2)⁻¹) ^ infc ch t s = Q at h4 ⊢
      split_ifs <;> linarith
    have h3 : f1 (addR s) ≤ f1 s := by
      simp only [hf1, h1]; split_ifs <;> linarith
    have h4 : f2 (addR s) = f2 s := by simp only [hf2, resi_addR]
    have h5 : f3 (addR s) = f3 s := by simp only [hf3, resi_addR]
    change f1 _ + f2 _ + f3 _ ≤ f1 _ + f2 _ + f3 _
    linarith

/-- The root of `t` starts a path of `r` vertices with at most `L` children each, which leads to
a tree in `G`. -/
private def LPr (G : Tr → Prop) (L : ℕ) : ℕ → Tr → Prop
  | 0, t => G t
  | r + 1, t => t [] ≤ L ∧ ∃ i < t [], LPr G L r (sub i t)

/-- The children with at most `K` children, of a vertex with at most `K` children. -/
private def chL (K : ℕ) (t : Tr) : Finset ℕ :=
  if t [] ≤ K then (Finset.range (t [])).filter fun i => t [i] ≤ K else ∅

/-- Trees whose root is a star with paths to eight stars, `m` times iterated. -/
private def Good (K0 K L r : ℕ) : ℕ → Tr → Prop
  | 0, t => K0 ≤ t [] ∧ t [] ≤ K
  | m + 1, t => (K0 ≤ t [] ∧ t [] ≤ K) ∧ K0 ≤ 2 * (chL K t).card ∧
      ∃ J ⊆ Finset.range (t []), J.card = 8 ∧ ∀ j ∈ J, LPr (Good K0 K L r m) L r (sub j t)

private lemma Good.le {K0 K L r m : ℕ} {t : Tr} (h : Good K0 K L r m t) : t [] ≤ K := by
  cases m with
  | zero => exact h.2
  | succ m => exact h.1.2

private lemma LPr.le {K0 K L r m k : ℕ} (hL : L ≤ K) {t : Tr} (h : LPr (Good K0 K L r m) L k t) :
    t [] ≤ K := by
  cases k with
  | zero => exact Good.le h
  | succ k => exact h.1.trans hL

private lemma mem_chL {K i : ℕ} {t : Tr} (h : t [] ≤ K) (hi : i < t []) (h' : t [i] ≤ K) :
    i ∈ chL K t := by
  rw [chL, ite_eq_left h]; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h'⟩

/-- **Lower bound with stars.** -/
private lemma exists_SL_of_Good {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) {K0 K L r : ℕ}
    (hL : L ≤ K) (hK0 : 24 ≤ lam ^ 2 * K0)
    (hε : 96 * Real.exp (-(lam ^ 2 * K0 / 72)) ≤ lam * (lam / 8) ^ r) (m : ℕ) :
    ∀ n ≤ m, ∀ t, Good K0 K L r m t → ∃ φ, SL (chL K) lam n t φ := by
  induction m with
  | zero => intro n hn t _; rw [Nat.le_zero.1 hn]; exact ⟨_, SL_zero _ _ _⟩
  | succ m ih =>
    have hq0 : 0 < lam / 8 := by positivity
    have hq1 : lam / 8 ≤ 1 := by linarith
    have hpath : ∀ k, ∀ n ≤ m, ∀ t, LPr (Good K0 K L r m) L k t →
        ∃ a b, PP (chL K) lam n t ((lam / 8) ^ k) a b := by
      intro k
      induction k with
      | zero =>
        intro n hn t ht
        obtain ⟨φ, hφ⟩ := ih n hn t ht
        exact ⟨_, _, by simpa using hφ.toPP⟩
      | succ k ihk =>
        intro n hn t ht
        rcases n with _ | n
        · exact ⟨_, _, (SL_zero (chL K) lam t).toPP.mono (pow_le_one₀ hq0.le hq1)⟩
        · obtain ⟨h1, i, hi, h2⟩ := ht
          obtain ⟨a, b, hab⟩ := ihk n (by omega) _ h2
          have h3 := hab.step hlam hlam1 (mem_chL (h1.trans hL) hi (h2.le hL)) (pow_pos hq0 _)
            (pow_le_one₀ hq0.le hq1)
          rw [pow_succ']
          exact ⟨_, _, h3⟩
    intro n hn t ht
    rcases n with _ | n
    · exact ⟨_, SL_zero _ _ _⟩
    obtain ⟨h1, h2, J, hJ, hJ8, h3⟩ := ht
    have h4 : ∀ j, ∃ a b, j ∈ J → PP (chL K) lam n (sub j t) ((lam / 8) ^ r) a b := by
      intro j
      by_cases hj : j ∈ J
      · obtain ⟨a, b, hab⟩ := hpath r n (by omega) _ (h3 j hj)
        exact ⟨a, b, fun _ => hab⟩
      · exact ⟨fun _ => 0, fun _ => 0, fun h => absurd h hj⟩
    choose a b hab using h4
    have h5 : (K0 : ℝ) ≤ 2 * (chL K t).card := by exact_mod_cast h2
    have h6 : lam ^ 2 * K0 ≤ lam ^ 2 * (2 * (chL K t).card) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    refine SL.star hlam hlam1 (J := J) (fun j hj => mem_chL h1.2 (Finset.mem_range.1 (hJ hj))
      ((h3 j hj).le hL)) hJ8 (pow_pos hq0 r) (a := a) (b := b) (fun j hj => hab j hj)
      (by linarith) (le_trans ?_ hε)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    linarith

private lemma le_hitP_of_Good {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) {K0 K L r : ℕ}
    (hL : L ≤ K) (hK0 : 24 ≤ lam ^ 2 * K0)
    (hε : 96 * Real.exp (-(lam ^ 2 * K0 / 72)) ≤ lam * (lam / 8) ^ r) {n : ℕ} (hn : 0 < n) {t : Tr}
    (ht : Good K0 K L r n t) : ENNReal.ofReal (1 / 4) ≤ hitP (chL K) lam n t := by
  obtain ⟨φ, hφ⟩ := exists_SL_of_Good hlam hlam1 hL hK0 hε n n le_rfl t ht
  exact hφ.le_hitP hlam hn

/-! ### The joint law of the tree and of the clocks -/

/-- The law of the offspring counts. -/
private noncomputable def treeLaw (ν : Measure ℕ) : Measure Tr := Measure.infinitePi fun _ => ν

/-- The law of all the clocks. -/
private noncomputable def clkLaw : Measure (Clk → ℕ → ℝ) := Measure.infinitePi fun _ => ringLaw

private instance instProbTreeLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (treeLaw ν) := by unfold treeLaw; infer_instance

private instance instProbClkLaw : IsProbabilityMeasure clkLaw := by unfold clkLaw; infer_instance

/-- The indices of the independent variables. -/
private abbrev Idx := List ℕ ⊕ (EdgeIdx × ℕ) ⊕ (List ℕ × ℕ)

/-- The index of an inter-arrival time of a clock. -/
private def toClk : Clk × ℕ → Idx
  | (.inl e, n) => .inr (.inl (e, n))
  | (.inr v, n) => .inr (.inr (v, n))

private lemma toClk_injective : Function.Injective toClk := by
  refine Function.LeftInverse.injective (g := fun i => match i with
    | .inl v => (.inr v, 0)
    | .inr (.inl (e, n)) => (.inl e, n)
    | .inr (.inr (v, n)) => (.inr v, n)) ?_
  rintro ⟨e | v, n⟩ <;> rfl

private lemma toClk_mem (p : Clk × ℕ) : toClk p ∈ Set.range (Sum.inr : _ → Idx) := by
  rcases p with ⟨e | v, n⟩
  · exact ⟨.inl (e, n), rfl⟩
  · exact ⟨.inr (v, n), rfl⟩

/-- The laws of the independent variables. -/
private noncomputable def idxLaw (ν : Measure ℕ) : Idx → Measure ℝ
  | .inl _ => ν.map (fun k : ℕ => (k : ℝ))
  | .inr _ => expMeasure 1

private lemma measurable_natCast' : Measurable fun k : ℕ => (k : ℝ) := measurable_from_nat

private instance instProbIdxLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] (i : Idx) :
    IsProbabilityMeasure (idxLaw ν i) := by
  cases i with
  | inl v => change IsProbabilityMeasure (ν.map (fun k : ℕ => (k : ℝ))); infer_instance
  | inr v => exact instProbExp

private lemma measurable_treePart :
    Measurable fun (y : Idx → ℝ) (v : List ℕ) => ⌊y (.inl v)⌋₊ :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).nat_floor

private lemma measurable_clkPart :
    Measurable fun (y : Idx → ℝ) (c : Clk) (n : ℕ) => y (toClk (c, n)) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

private lemma map_idxLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (Measure.infinitePi (idxLaw ν)).map (fun y => ((fun v => ⌊y (.inl v)⌋₊ : Tr),
      (fun c n => y (toClk (c, n)) : Clk → ℕ → ℝ))) = (treeLaw ν).prod clkLaw := by
  have hi : iIndepFun (fun (i : Idx) (y : Idx → ℝ) => y i) (Measure.infinitePi (idxLaw ν)) :=
    iIndepFun_infinitePi (P := idxLaw ν) (X := fun _ x => x) fun _ => measurable_id
  have h := hi.indepFun_set (Set.range Sum.inl) (Set.range Sum.inr)
    Set.isCompl_range_inl_range_inr.disjoint fun i => measurable_pi_apply i
  have h2 : IndepFun (fun (y : Idx → ℝ) (v : List ℕ) => ⌊y (.inl v)⌋₊)
      (fun (y : Idx → ℝ) (c : Clk) (n : ℕ) => y (toClk (c, n)))
      (Measure.infinitePi (idxLaw ν)) := by
    have hφ : Measurable fun (z : Set.range (Sum.inl : List ℕ → Idx) → ℝ) (v : List ℕ) =>
        ⌊z ⟨.inl v, v, rfl⟩⌋₊ := Measurable.of_eval fun _ => (measurable_pi_apply _).nat_floor
    have hψ : Measurable fun (z : Set.range (Sum.inr : _ → Idx) → ℝ) (c : Clk) (n : ℕ) =>
        z ⟨toClk (c, n), toClk_mem _⟩ :=
      Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
    exact h.comp hφ hψ
  rw [h2.map_prod_eq_prod_map_map measurable_treePart.aemeasurable measurable_clkPart.aemeasurable]
  congr 1
  · have e1 : (fun (y : Idx → ℝ) (v : List ℕ) => ⌊y (.inl v)⌋₊) =
        (fun (x : List ℕ → ℝ) v => ⌊x v⌋₊) ∘ fun y v => y (.inl v) := rfl
    have hm1 : Measurable fun (x : List ℕ → ℝ) v => ⌊x v⌋₊ :=
      Measurable.of_eval fun _ => (measurable_pi_apply _).nat_floor
    have hm2 : Measurable fun (y : Idx → ℝ) (v : List ℕ) => y (.inl v) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    rw [e1, ← Measure.map_map hm1 hm2,
      Measure.map_infinitePi_infinitePi_of_inj (P := idxLaw ν) (f := Sum.inl) Sum.inl_injective]
    have e2 := Measure.infinitePi_map_pi (fun v : List ℕ => idxLaw ν (.inl v))
      (f := fun _ x => ⌊x⌋₊) fun _ => Nat.measurable_floor
    rw [e2, treeLaw]
    congr 1
    funext v
    change (ν.map (fun k : ℕ => (k : ℝ))).map _ = ν
    rw [Measure.map_map Nat.measurable_floor measurable_natCast']
    have : ((fun x : ℝ => ⌊x⌋₊) ∘ fun k : ℕ => (k : ℝ)) = id := by funext k; simp
    rw [this, Measure.map_id]
  · have e1 : (fun (y : Idx → ℝ) (c : Clk) (n : ℕ) => y (toClk (c, n))) =
        (MeasurableEquiv.curry Clk ℕ ℝ) ∘ fun y p => y (toClk p) := rfl
    have e3 : (fun p : Clk × ℕ => idxLaw ν (toClk p)) = fun _ => expMeasure 1 := by
      funext p; rcases p with ⟨e | v, n⟩ <;> rfl
    have hm2 : Measurable fun (y : Idx → ℝ) (p : Clk × ℕ) => y (toClk p) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    rw [e1, ← Measure.map_map (MeasurableEquiv.measurable _) hm2,
      Measure.map_infinitePi_infinitePi_of_inj (P := idxLaw ν) toClk_injective, e3]
    exact Measure.infinitePi_map_curry (fun (_ : Clk) (_ : ℕ) => expMeasure 1)

/-- The clocks at the sample point `ω`. -/
private def clkOf {Ω : Type*} (arrT : EdgeIdx → ℕ → Ω → ℝ) (recT : List ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    Clk → ℕ → ℝ
  | .inl e, n => arrT e n ω
  | .inr v, n => recT v n ω

/-- The offspring counts and the clocks are independent and have the laws `treeLaw ν` and
`clkLaw`. -/
private lemma hasLaw_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℕ} [IsProbabilityMeasure ν] {ξ : List ℕ → Ω → ℕ}
    {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ}
    (hξ : ∀ v : List ℕ, HasLaw (ξ v) ν P)
    (harr : ∀ (e : EdgeIdx) (n : ℕ), HasLaw (arrT e n) (expMeasure 1) P)
    (hrec : ∀ (v : List ℕ) (n : ℕ), HasLaw (recT v n) (expMeasure 1) P)
    (hind : iIndepFun (β := fun _ : List ℕ ⊕ (EdgeIdx × ℕ) ⊕ (List ℕ × ℕ) => ℝ)
      (fun j ω => match j with
        | .inl v => (ξ v ω : ℝ)
        | .inr (.inl (e, n)) => arrT e n ω
        | .inr (.inr (v, n)) => recT v n ω) P) :
    HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω)) ((treeLaw ν).prod clkLaw) P := by
  set Y : Ω → Idx → ℝ := fun ω j => match j with
        | .inl v => (ξ v ω : ℝ)
        | .inr (.inl (e, n)) => arrT e n ω
        | .inr (.inr (v, n)) => recT v n ω with hY
  have h1 : ∀ i, HasLaw (fun ω => Y ω i) (idxLaw ν i) P := by
    rintro (v | ⟨e, n⟩ | ⟨v, n⟩)
    · refine ⟨measurable_natCast'.comp_aemeasurable (hξ v).aemeasurable, ?_⟩
      change P.map ((fun k : ℕ => (k : ℝ)) ∘ ξ v) = ν.map (fun k : ℕ => (k : ℝ))
      rw [← AEMeasurable.map_map_of_aemeasurable measurable_natCast'.aemeasurable
        (hξ v).aemeasurable, (hξ v).map_eq]
    · exact harr e n
    · exact hrec v n
  have hYm : AEMeasurable Y P := aemeasurable_pi_iff.2 fun i => (h1 i).aemeasurable
  have h2 : HasLaw Y (Measure.infinitePi (idxLaw ν)) P := hind.hasLaw_infinitePi h1 hYm
  have hm := measurable_treePart.prodMk measurable_clkPart
  have e : (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω)) =
      (fun y : Idx → ℝ => ((fun v => ⌊y (.inl v)⌋₊ : Tr),
        (fun c n => y (toClk (c, n)) : Clk → ℕ → ℝ))) ∘ Y := by
    funext ω
    refine Prod.ext ?_ ?_
    · funext v; simp [hY]
    · funext c n; rcases c with e | v <;> rfl
  rw [e]
  refine ⟨hm.comp_aemeasurable hYm, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hYm, h2.map_eq, map_idxLaw]

/-- Lists, as the empty list and pairs of head and tail. -/
private def listOption : List ℕ ≃ Option (ℕ × List ℕ) where
  toFun l := match l with
    | [] => none
    | i :: v => some (i, v)
  invFun o := match o with
    | none => []
    | some (i, v) => i :: v
  left_inv l := by cases l <;> rfl
  right_inv o := by rcases o with _ | ⟨i, v⟩ <;> rfl

/-- The offspring count of the root and the subtrees of its potential children are independent. -/
private lemma lintegral_treeLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] {G : ℕ × (ℕ → Tr) → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ t, G (t [], fun i => sub i t) ∂(treeLaw ν) =
      ∫⁻ k, ∫⁻ g, G (k, g) ∂(Measure.infinitePi fun _ : ℕ => treeLaw ν) ∂ν := by
  have hc : Measurable (MeasurableEquiv.curry ℕ (List ℕ) ℕ) := MeasurableEquiv.measurable _
  have h := lintegral_infinitePi_option listOption ν
    (G := fun p => G (p.1, MeasurableEquiv.curry ℕ (List ℕ) ℕ p.2))
    (hG.comp (measurable_fst.prodMk (hc.comp measurable_snd)))
  refine h.trans (lintegral_congr fun k => ?_)
  have h2 : (Measure.infinitePi fun _ : ℕ => treeLaw ν) =
      (Measure.infinitePi fun _ : ℕ × List ℕ => ν).map (MeasurableEquiv.curry ℕ (List ℕ) ℕ) :=
    (Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : List ℕ) => ν)).symm
  rw [h2]
  exact (lintegral_map (f := fun g => G (k, g))
    (hG.comp (measurable_const.prodMk measurable_id)) hc).symm

private lemma measurable_sub (i : ℕ) : Measurable (sub i) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-! ### Infection chains and the finite processes -/

/-- The clock configurations for which the process on the clocks `F` reaches depth `n`. -/
private def hitSet (lam : ℝ) (F : Finset Clk) (n : ℕ) : Set (F → ℕ → ℝ) :=
  ⋃ N, Hit (fun j : F => rate lam j.1) (fun j : F => upd j.1) (tgtS {v | n ≤ v.length}) N
    ({[]}, {[]})

/-- The trees and clocks for which the process reaches depth `n`. -/
private def hitEv (ch : Tr → Finset ℕ) (lam : ℝ) (n : ℕ) : Set (Tr × (Clk → ℕ → ℝ)) :=
  {p | (fun j : clocks ch n p.1 => p.2 j.1) ∈ hitSet lam (clocks ch n p.1) n}

private lemma measurableSet_IsV {ch : Tr → Finset ℕ} (hch : ∀ i, MeasurableSet {t | i ∈ ch t})
    (v : List ℕ) : MeasurableSet {t | IsV ch t v} := by
  induction v with
  | nil => simp [IsV]
  | cons i v ih => exact (hch i).inter (measurable_sub i ih)

private lemma measurableSet_clocks {ch : Tr → Finset ℕ} (hch : ∀ i, MeasurableSet {t | i ∈ ch t})
    (n : ℕ) (F : Finset Clk) : MeasurableSet {t | clocks ch n t = F} := by
  have h : ∀ c : Clk, MeasurableSet {t | c ∈ clocks ch n t} := by
    rintro (⟨u, k, b⟩ | v)
    · simp only [inl_mem_clocks]
      exact (MeasurableSet.const _).inter (measurableSet_IsV hch _)
    · simp only [inr_mem_clocks]
      exact (MeasurableSet.const _).inter (measurableSet_IsV hch _)
  have h2 : {t | clocks ch n t = F} = ⋂ c : Clk, {t | c ∈ clocks ch n t ↔ c ∈ F} := by
    ext t; simp [Finset.ext_iff]
  rw [h2]
  refine MeasurableSet.iInter fun c => ?_
  by_cases hc : c ∈ F
  · simpa [hc] using h c
  · have h3 : {t | c ∈ clocks ch n t ↔ c ∈ F} = {t | c ∈ clocks ch n t}ᶜ := by ext t; simp [hc]
    rw [h3]; exact (h c).compl

private lemma hitEv_eq (ch : Tr → Finset ℕ) (lam : ℝ) (n : ℕ) : hitEv ch lam n =
    ⋃ F : Finset Clk, {t | clocks ch n t = F} ×ˢ
      {X : Clk → ℕ → ℝ | (fun j : F => X j.1) ∈ hitSet lam F n} := by
  ext ⟨t, X⟩
  simp only [hitEv, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
  exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨F, h1, h2⟩ => by subst h1; exact h2⟩

private lemma measurableSet_hitSet (lam : ℝ) (F : Finset Clk) (n : ℕ) :
    MeasurableSet (hitSet lam F n) := MeasurableSet.iUnion fun N => measurableSet_Hit _ _ _ N _

private lemma measurable_restr (F : Finset Clk) :
    Measurable fun (X : Clk → ℕ → ℝ) (j : F) => X j.1 :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private lemma measurableSet_hitEv {ch : Tr → Finset ℕ} (hch : ∀ i, MeasurableSet {t | i ∈ ch t})
    (lam : ℝ) (n : ℕ) : MeasurableSet (hitEv ch lam n) := by
  rw [hitEv_eq]
  exact MeasurableSet.iUnion fun F => (measurableSet_clocks hch n F).prod
    (measurable_restr F (measurableSet_hitSet lam F n))

private lemma clkLaw_restr (F : Finset Clk) {B : Set (F → ℕ → ℝ)} (hB : MeasurableSet B) :
    clkLaw {X | (fun j : F => X j.1) ∈ B} = clockLaw F B := by
  have h : clkLaw.map (fun (X : Clk → ℕ → ℝ) (j : F) => X j.1) = clockLaw F :=
    Measure.infinitePi_map_restrict (μ := fun _ : Clk => ringLaw) (I := F)
  rw [← h, Measure.map_apply (measurable_restr F) hB]; rfl

private lemma measure_hitEv {ch : Tr → Finset ℕ} (hch : ∀ i, MeasurableSet {t | i ∈ ch t})
    (lam : ℝ) (n : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ((treeLaw ν).prod clkLaw) (hitEv ch lam n) = ∫⁻ t, hitP ch lam n t ∂(treeLaw ν) := by
  rw [Measure.prod_apply (measurableSet_hitEv hch lam n)]
  exact lintegral_congr fun t => clkLaw_restr (clocks ch n t) (measurableSet_hitSet lam _ n)

/-- The clocks for which all inter-arrival times are positive and all clocks ring for ever. -/
private def goodClk : Set (Clk → ℕ → ℝ) :=
  {X | (∀ c k, 0 < X c k) ∧ ∀ c (M : ℝ), ∃ k, M < ∑ j ∈ Finset.range (k + 1), X c j}

private lemma ae_ringLaw_pos : ∀ᵐ y ∂ringLaw, ∀ k, 0 < y k := by
  refine ae_all_iff.2 fun k => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) k).quasiMeasurePreserving.ae
    ae_pos_expMeasure

private lemma lintegral_exp_sum (n : ℕ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-∑ j ∈ Finset.range n, y j)) ∂ringLaw =
      ENNReal.ofReal (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := lintegral_infinitePi_head_tail (expMeasure 1) (G := fun p : ℝ × (ℕ → ℝ) =>
      ENNReal.ofReal (Real.exp (-p.1)) *
        ENNReal.ofReal (Real.exp (-∑ j ∈ Finset.range n, p.2 j))) (by fun_prop)
    have e : ∀ y : ℕ → ℝ, ENNReal.ofReal (Real.exp (-∑ j ∈ Finset.range (n + 1), y j)) =
        ENNReal.ofReal (Real.exp (-y 0)) *
          ENNReal.ofReal (Real.exp (-∑ j ∈ Finset.range n, seqTail y j)) := by
      intro y
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Finset.sum_range_succ']
      congr 2; simp only [seqTail]; ring
    simp only [e]
    rw [ringLaw, h]
    have h2 : ∀ a : ℝ, ∫⁻ f, ENNReal.ofReal (Real.exp (-a)) *
        ENNReal.ofReal (Real.exp (-∑ j ∈ Finset.range n, f j))
          ∂(Measure.infinitePi fun _ : ℕ => expMeasure 1) =
        ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal (1 / 2) ^ n := by
      intro a
      rw [lintegral_const_mul _ (by fun_prop)]
      congr 1
    simp only [h2]
    rw [lintegral_mul_const _ (by fun_prop), pow_succ', lintegral_expMeasure_one (by fun_prop)]
    congr 1
    have := lintegral_expDens_exp (c := 1) zero_le_one
    simp only [one_mul] at this
    rw [this]; norm_num

private lemma ae_ringLaw_div :
    ∀ᵐ y ∂ringLaw, ∀ M : ℝ, ∃ k, M < ∑ j ∈ Finset.range (k + 1), y j := by
  have h : ∀ᵐ y ∂ringLaw, ∀ M : ℕ, ∃ k, (M : ℝ) < ∑ j ∈ Finset.range (k + 1), y j := by
    refine ae_all_iff.2 fun M => ?_
    rw [ae_iff]
    simp only [not_exists, not_lt]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have hlim : Tendsto
        (fun n : ℕ => ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (1 / 2) ^ (n + 1))
        atTop (𝓝 0) := by
      have := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := ENNReal.ofReal (1 / 2))
        (by rw [ENNReal.ofReal_lt_one]; norm_num)).comp (tendsto_add_atTop_nat 1)
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp M)) this
        (Or.inr ENNReal.ofReal_ne_top)
    obtain ⟨n, hn⟩ := (hlim.eventually (Iic_mem_nhds
      (by exact_mod_cast hε : (0 : ℝ≥0∞) < ε))).exists
    rw [zero_add]
    refine le_trans ?_ (Set.mem_Iic.1 hn)
    have hsub : {y : ℕ → ℝ | ∀ k, ∑ j ∈ Finset.range (k + 1), y j ≤ M} ⊆
        {y | 1 ≤ ENNReal.ofReal (Real.exp M) *
          ENNReal.ofReal (Real.exp (-∑ j ∈ Finset.range (n + 1), y j))} := by
      intro y hy
      have h1 := hy n
      rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      rw [ENNReal.one_le_ofReal]
      exact Real.one_le_exp (by linarith)
    have hmeas : Measurable fun y : ℕ → ℝ => ENNReal.ofReal (Real.exp M) *
        ENNReal.ofReal (Real.exp (-∑ j ∈ Finset.range (n + 1), y j)) := by fun_prop
    calc _ ≤ ringLaw {y | 1 ≤ ENNReal.ofReal (Real.exp M) *
          ENNReal.ofReal (Real.exp (-∑ j ∈ Finset.range (n + 1), y j))} := measure_mono hsub
      _ = 1 * ringLaw {y | 1 ≤ ENNReal.ofReal (Real.exp M) *
          ENNReal.ofReal (Real.exp (-∑ j ∈ Finset.range (n + 1), y j))} := (one_mul _).symm
      _ ≤ _ := mul_meas_ge_le_lintegral hmeas 1
      _ = _ := by rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_sum]
  refine h.mono fun y hy M => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt M
  obtain ⟨k, hk⟩ := hy m
  exact ⟨k, hm.trans hk⟩

private lemma ae_goodClk : ∀ᵐ X ∂clkLaw, X ∈ goodClk := by
  have h : ∀ᵐ X ∂clkLaw, ∀ c : Clk, (∀ k, 0 < X c k) ∧
      ∀ M : ℝ, ∃ k, M < ∑ j ∈ Finset.range (k + 1), X c j := by
    refine ae_all_iff.2 fun c => ?_
    exact (measurePreserving_eval_infinitePi (fun _ : Clk => ringLaw)
      c).quasiMeasurePreserving.ae (ae_ringLaw_pos.and ae_ringLaw_div)
  exact h.mono fun X hX => ⟨fun c => (hX c).1, fun c => (hX c).2⟩

/-- Almost surely, infection chains to depth `n` lead the finite processes to depth `n`. -/
private lemma ae_chained {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : ∀ᵐ X ∂clkLaw, ∀ F : Finset Clk,
    (.inr [] : Clk) ∈ F → ∀ N, (fun j : F => X j.1) ∈ Chained (fun j : F => rate lam j.1)
      {v | n ≤ v.length} N ({[]}, {[]}) → (fun j : F => X j.1) ∈ hitSet lam F n := by
  refine ae_all_iff.2 fun F => ?_
  by_cases hF : (.inr [] : Clk) ∈ F
  swap
  · exact Eventually.of_forall fun X h => absurd h hF
  have instLocalAuto1 : Nonempty F := ⟨⟨_, hF⟩⟩
  have h : ∀ᵐ X ∂clkLaw, ∀ N, (fun j : F => X j.1) ∈ Chained (fun j : F => rate lam j.1)
      {v | n ≤ v.length} N ({[]}, {[]}) → (fun j : F => X j.1) ∈ hitSet lam F n := by
    refine ae_all_iff.2 fun N => ?_
    have h0 := Chained_diff_Hit (F := F) (r := fun j : F => rate lam j.1)
      (fun j => rate_pos hlam j.1) {v | n ≤ v.length} N ({[]}, {[]})
    obtain ⟨B, hB1, hB2, hB3⟩ := exists_measurable_superset_of_null h0
    have h1 : clkLaw {X | (fun j : F => X j.1) ∈ B} = 0 := by rw [clkLaw_restr F hB2, hB3]
    refine (measure_eq_zero_iff_ae_notMem.1 h1).mono fun X hX hc => ?_
    by_contra hh
    exact hX (hB1 ⟨hc, fun h => hh (Set.mem_iUnion.2 ⟨N, h⟩)⟩)
  exact h.mono fun X hX _ => hX

section Link

variable {Ω : Type*} {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ} {ω : Ω} {lam : ℝ}

private lemma ring_arr {F : Finset Clk} {e : EdgeIdx} (h : (.inl e : Clk) ∈ F) (j : ℕ) :
    arrTime arrT e j ω / lam ∈ rings (fun j : F => rate lam j.1)
      (fun j : F => clkOf arrT recT ω j.1) (.inl e) := ⟨h, j, rfl⟩

private lemma ring_rec {F : Finset Clk} {v : List ℕ} {t : ℝ}
    (h : t ∈ rings (fun j : F => rate lam j.1) (fun j : F => clkOf arrT recT ω j.1) (.inr v)) :
    ∃ m, recTime recT v m ω = t := by
  obtain ⟨_, m, hm⟩ := h
  exact ⟨m, by rw [hm]; simp [rate, recTime, clkOf]⟩

private lemma TC.mono {R : Clk → Set ℝ} {tgt : Set (List ℕ)} {H H' : ℝ} (hH : H ≤ H')
    {v : List ℕ} {s : ℝ} (h : TC R tgt H v s) : TC R tgt H' v s := by
  induction h with
  | last e hv ht hst h1 hrec hd => exact .last e hv ht hst (h1.trans hH) hrec hd
  | cons e hv ht hst h1 hrec _ ih => exact .cons e hv ht hst (h1.trans hH) hrec ih

/-- An infection path to depth `n` is an infection chain on the clocks up to depth `n`. -/
private lemma exists_TC_of_chain {tree : List ℕ → Ω → Prop} {ch : Tr → Finset ℕ} {t : Tr} {n : ℕ}
    (htree : ∀ v, tree v ω → IsV ch t v) : ∀ (hops : List InfectHop) (hne : hops ≠ []) (s : ℝ),
    (hops.head hne).src.length < n → n ≤ (hops.getLast hne).dst.length →
    IsInfectChain arrT recT tree lam ω hops s →
    ∃ H, TC (rings (fun j : clocks ch n t => rate lam j.1)
      (fun j : clocks ch n t => clkOf arrT recT ω j.1)) {v | n ≤ v.length} H
      (hops.head hne).src s := by
  intro hops
  induction hops with
  | nil => intro h; exact absurd rfl h
  | cons h tl ih =>
    intro hne s hsrc hlast hc
    obtain ⟨⟨h1, h2, -, h3, h4, h5⟩, h6, h7⟩ := hc
    simp only [List.head_cons] at hsrc ⊢
    have he : esrc h.edge = h.src ∧ edst h.edge = h.dst ∧ (.inl h.edge : Clk) ∈ clocks ch n t := by
      obtain ⟨i, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h3
      · rw [e1]
        refine ⟨by simp [esrc], by simp [edst, e2], inl_mem_clocks.2 ⟨hsrc, ?_⟩⟩
        rw [← e2]; exact htree _ h2
      · rw [e1]
        refine ⟨by simp [esrc, e2], by simp [edst], inl_mem_clocks.2 ⟨?_, ?_⟩⟩
        · rw [e2] at hsrc; simp at hsrc; omega
        · rw [← e2]; exact htree _ h1
    obtain ⟨he1, he2, he3⟩ := he
    have hrec : ∀ t' ∈ rings (fun j : clocks ch n t => rate lam j.1)
        (fun j : clocks ch n t => clkOf arrT recT ω j.1) (.inr h.src),
        ¬ (s < t' ∧ t' < arrTime arrT h.edge h.ev ω / lam) := by
      intro t' ht' hlt
      obtain ⟨m, rfl⟩ := ring_rec ht'
      exact h5 m hlt
    by_cases hd : n ≤ h.dst.length
    · exact ⟨_, .last h.edge he1 (ring_arr he3 h.ev) h4 le_rfl hrec (by rw [he2]; exact hd)⟩
    · cases tl with
      | nil => exact absurd (by simpa using hlast) hd
      | cons h' tl =>
        have h6' : h'.src = h.dst := h6
        obtain ⟨H, hH⟩ := ih (by simp) _ (by simpa [h6'] using not_le.1 hd)
          (by simpa using hlast) h7
        simp only [List.head_cons, h6'] at hH
        refine ⟨max H (arrTime arrT h.edge h.ev ω / lam), .cons h.edge he1 (ring_arr he3 h.ev) h4
          (le_max_right _ _) hrec ?_⟩
        rw [he2]; exact hH.mono (le_max_left _ _)

private lemma chained_of_everInfected (hlam : 0 < lam) {tree : List ℕ → Ω → Prop}
    {ch : Tr → Finset ℕ} {t : Tr} {n : ℕ} (htree : ∀ v, tree v ω → IsV ch t v) (hn : 0 < n)
    (hg : clkOf arrT recT ω ∈ goodClk) {v : List ℕ} (hv : n ≤ v.length)
    (h : everInfected arrT recT tree lam v ω) :
    ∃ N, (fun j : clocks ch n t => clkOf arrT recT ω j.1) ∈ Chained
      (fun j : clocks ch n t => rate lam j.1) {v | n ≤ v.length} N ({[]}, {[]}) := by
  obtain ⟨hops, hne, h1, h2, h3⟩ := h
  obtain ⟨H, hH⟩ := exists_TC_of_chain htree hops hne 0 (by rw [h1]; simpa using hn)
    (by rw [h2]; exact hv) h3
  rw [h1] at hH
  have hc : ∀ i : clocks ch n t, ∃ k, H < (∑ j ∈ Finset.range (k + 1),
      clkOf arrT recT ω i.1 j) / rate lam i.1 := by
    intro i
    obtain ⟨k, hk⟩ := hg.2 i.1 (H * rate lam i.1)
    exact ⟨k, (lt_div_iff₀ (rate_pos hlam i.1)).2 hk⟩
  choose c hc using hc
  exact ⟨∑ i, c i, fun i k => hg.1 i.1 k, Or.inr ⟨[], by simp, H, hH, c, le_rfl, hc⟩⟩

/-- An infection chain on the clocks up to depth `n` is an infection path. -/
private lemma exists_chain_of_TC {tree : List ℕ → Ω → Prop} {F : Finset Clk}
    (hF : ∀ e, (.inl e : Clk) ∈ F → tree (esrc e) ω ∧ tree (edst e) ω ∧ (.inr (esrc e) : Clk) ∈ F)
    {tgt : Set (List ℕ)} {H : ℝ} {v : List ℕ} {s : ℝ}
    (h : TC (rings (fun j : F => rate lam j.1) (fun j : F => clkOf arrT recT ω j.1)) tgt H v s)
    (hs : 0 ≤ s) : ∃ (hops : List InfectHop) (hne : hops ≠ []), (hops.head hne).src = v ∧
      (hops.getLast hne).dst ∈ tgt ∧ IsInfectChain arrT recT tree lam ω hops s := by
  have key : ∀ (e : EdgeIdx) (j : ℕ) (s : ℝ), (.inl e : Clk) ∈ F → 0 ≤ s →
      s ≤ arrTime arrT e j ω / lam → (∀ t' ∈ rings (fun j : F => rate lam j.1)
        (fun j : F => clkOf arrT recT ω j.1) (.inr (esrc e)),
          ¬ (s < t' ∧ t' < arrTime arrT e j ω / lam)) →
      IsInfectStep arrT recT tree lam s (esrc e) (edst e) e j ω := by
    intro e j s he hs hst hrec
    obtain ⟨h1, h2, h3⟩ := hF e he
    refine ⟨h1, h2, hs, ?_, hst, fun m hm => hrec _ ⟨h3, m, ?_⟩ hm⟩
    · obtain ⟨u, k, b⟩ := e
      cases b
      · exact ⟨k, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨k, Or.inl ⟨rfl, rfl⟩⟩
    · simp [rate, recTime, clkOf]
  induction h with
  | @last v s t e hv ht hst _ hrec hd =>
    obtain ⟨he, j, rfl⟩ := ht
    subst hv
    exact ⟨[⟨esrc e, edst e, e, j⟩], by simp, rfl, hd, key e j s he hs hst hrec, trivial, trivial⟩
  | @cons v s t e hv ht hst _ hrec _ ih =>
    obtain ⟨he, j, rfl⟩ := ht
    subst hv
    obtain ⟨hops, hne, h1, h2, h3⟩ := ih (hs.trans hst)
    cases hops with
    | nil => exact absurd rfl hne
    | cons h' tl =>
      refine ⟨⟨esrc e, edst e, e, j⟩ :: h' :: tl, by simp, rfl, by simpa using h2,
        key e j s he hs hst hrec, by simpa using h1, h3⟩

private lemma everInfected_of_hitSet (hlam : 0 < lam) {tree : List ℕ → Ω → Prop} {F : Finset Clk}
    (hF : ∀ e, (.inl e : Clk) ∈ F → tree (esrc e) ω ∧ tree (edst e) ω ∧ (.inr (esrc e) : Clk) ∈ F)
    {n : ℕ} (hn : 0 < n) (hg : clkOf arrT recT ω ∈ goodClk)
    (h : (fun j : F => clkOf arrT recT ω j.1) ∈ hitSet lam F n) :
    ∃ v, n ≤ v.length ∧ everInfected arrT recT tree lam v ω := by
  obtain ⟨N, hN⟩ := Set.mem_iUnion.1 h
  rcases exists_TC_of_Hit (fun j => rate_pos hlam j.1) _ N (fun i k => hg.1 i.1 k) hN with
    ⟨v, hv, hv'⟩ | ⟨v, hv, H, hH⟩
  · rw [Finset.mem_singleton.1 hv] at hv'
    exact absurd (show n ≤ 0 from hv') (not_le.2 hn)
  · rw [Finset.mem_singleton.1 hv] at hH
    obtain ⟨hops, hne, h1, h2, h3⟩ := exists_chain_of_TC hF hH le_rfl
    exact ⟨_, h2, hops, hne, h1, rfl, h3⟩

private lemma everInfected_mono {tree tree' : List ℕ → Ω → Prop}
    (h : ∀ v, tree v ω → tree' v ω) {v : List ℕ} (hv : everInfected arrT recT tree lam v ω) :
    everInfected arrT recT tree' lam v ω := by
  obtain ⟨hops, hne, h1, h2, h3⟩ := hv
  refine ⟨hops, hne, h1, h2, ?_⟩
  clear h1 h2 hne
  generalize (0 : ℝ) = s at h3 ⊢
  induction hops generalizing s with
  | nil => trivial
  | cons a tl ih =>
    obtain ⟨⟨h4, h5, h6⟩, h7, h8⟩ := h3
    exact ⟨⟨h _ h4, h _ h5, h6⟩, h7, ih _ h8⟩

end Link

/-! ### The trees of the statement -/

/-- The children of a vertex with at most `T` children. -/
private def chU (T : ℕ) (t : Tr) : Finset ℕ := if t [] ≤ T then Finset.range (t []) else ∅

private lemma mem_chU {T i : ℕ} {t : Tr} : i ∈ chU T t ↔ t [] ≤ T ∧ i < t [] := by
  unfold chU; split_ifs with h <;> simp [h]

private lemma mem_chL' {K i : ℕ} {t : Tr} : i ∈ chL K t ↔ t [] ≤ K ∧ i < t [] ∧ t [i] ≤ K := by
  unfold chL; split_ifs with h <;> simp [h]

private lemma IsV_of_inTree {Ω : Type*} {ξ : List ℕ → Ω → ℕ} {T : ℕ} {imm : Bool} {ω : Ω}
    {v : List ℕ} (h : inTree ξ T imm v ω) : IsV (chU T) (fun v => ξ v ω) v := by
  have h1 := h.1
  clear h
  induction v using List.reverseRecOn with
  | nil => trivial
  | append_singleton u i ih =>
    refine IsV_snoc.2 ⟨ih fun a j w hu => h1 a j (w ++ [i]) (by rw [hu]; simp), ?_⟩
    have h2 := h1 u i [] (by simp)
    exact mem_chU.2 ⟨by simpa [subAt] using h2.2, by simpa [subAt] using h2.1⟩

private lemma inTree_of_IsV {Ω : Type*} {ξ : List ℕ → Ω → ℕ} {K : ℕ} {ω : Ω}
    {v : List ℕ} (h0 : ξ [] ω ≤ K) (h : IsV (chL K) (fun v => ξ v ω) v) : inTree ξ K true v ω := by
  have h2 : ∀ (u : List ℕ) (i : ℕ) (w : List ℕ), v = u ++ [i] ++ w →
      i < ξ u ω ∧ ξ u ω ≤ K := by
    intro u i w hv
    rw [hv] at h
    have h3 := mem_chL'.1 (IsV_snoc.1 (IsV_append.1 h).1).2
    exact ⟨by simpa [subAt] using h3.2.1, by simpa [subAt] using h3.1⟩
  refine ⟨h2, fun _ => ?_⟩
  rcases List.eq_nil_or_concat v with hv | ⟨u, i, hv⟩
  · rw [hv]; exact h0
  · replace hv : v = u ++ [i] := by simpa using hv
    rw [hv] at h ⊢
    have h3 := mem_chL'.1 (IsV_snoc.1 h).2
    simpa [subAt] using h3.2.2

private lemma inTree_mono {Ω : Type*} {ξ : List ℕ → Ω → ℕ} {K T : ℕ} (hKT : K ≤ T) {imm : Bool}
    {ω : Ω} {v : List ℕ} (h : inTree ξ K true v ω) : inTree ξ T imm v ω :=
  ⟨fun u i w hv => ⟨(h.1 u i w hv).1, (h.1 u i w hv).2.trans hKT⟩, fun _ => (h.2 rfl).trans hKT⟩

private lemma measurableSet_chU (T i : ℕ) : MeasurableSet {t | i ∈ chU T t} := by
  simp only [mem_chU]
  have h : Measurable fun t : Tr => t [] := measurable_pi_apply _
  exact (h measurableSet_Iic).inter (h measurableSet_Ioi)

private lemma measurableSet_chL (K i : ℕ) : MeasurableSet {t | i ∈ chL K t} := by
  simp only [mem_chL']
  have h : ∀ v, Measurable fun t : Tr => t v := fun v => measurable_pi_apply _
  exact ((h []) measurableSet_Iic).inter (((h []) measurableSet_Ioi).inter
    ((h [i]) measurableSet_Iic))

/-! ### The survival probability and the finite processes -/

private lemma chain_last_mem {Ω : Type*} {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ}
    {ω : Ω} {lam : ℝ} {tree : List ℕ → Ω → Prop} : ∀ (hops : List InfectHop) (hne : hops ≠ [])
    (s : ℝ), IsInfectChain arrT recT tree lam ω hops s → tree (hops.getLast hne).dst ω := by
  intro hops
  induction hops with
  | nil => intro h; exact absurd rfl h
  | cons a tl ih =>
    intro hne s h
    cases tl with
    | nil => exact h.1.2.1
    | cons b tl => simpa using ih (by simp) _ h.2.2

section Surv

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ν : Measure ℕ} [IsProbabilityMeasure ν] {ξ : List ℕ → Ω → ℕ}
  {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ}

/-- The survival probability is at most the probability to reach depth `n`. -/
private lemma surv_le (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {lam : ℝ} (hlam : 0 < lam) (T : ℕ) (imm : Bool) {n : ℕ}
    (hn : 0 < n) : P {ω | {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω)
      lam v ω}.Infinite} ≤ ∫⁻ t, hitP (chU T) lam n t ∂(treeLaw ν) := by
  rw [← measure_hitEv (measurableSet_chU T) lam n ν,
    ← hZ.map_eq, Measure.map_apply_of_aemeasurable hZ.aemeasurable
      (measurableSet_hitEv (measurableSet_chU T) lam n)]
  have h1 : ∀ᵐ z ∂((treeLaw ν).prod clkLaw), z.2 ∈ goodClk :=
    Measure.quasiMeasurePreserving_snd.ae ae_goodClk
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := treeLaw ν) (ν := clkLaw)).ae
    (ae_chained hlam n)
  rw [← hZ.map_eq] at h1 h2
  refine measure_mono_ae ?_
  filter_upwards [ae_of_ae_map hZ.aemeasurable h1, ae_of_ae_map hZ.aemeasurable h2]
    with ω hω1 hω2 hω
  have hω' : {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite := hω
  obtain ⟨v, hv, hvn⟩ : ∃ v, everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω ∧
      n ≤ v.length := by
    by_contra hcon
    push Not at hcon
    refine hω' (((clocks (chU T) n fun v => ξ v ω).toRight).finite_toSet.subset fun v hv => ?_)
    refine Finset.mem_coe.2 (Finset.mem_toRight.2 (inr_mem_clocks.2 ⟨(hcon v hv).le, ?_⟩))
    obtain ⟨hops, hne, -, h4, h5⟩ := hv
    have := chain_last_mem hops hne 0 h5
    rw [h4] at this
    exact IsV_of_inTree this
  obtain ⟨N, hN⟩ := chained_of_everInfected (t := fun v => ξ v ω) hlam
    (fun v hv => IsV_of_inTree hv) hn hω1 hvn hv
  exact hω2 _ (root_mem_clocks _ _ _) N hN

/-- A lower bound for the probabilities to reach the depths is a lower bound for the survival
probability. -/
private lemma le_surv (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {lam : ℝ} (hlam : 0 < lam) {K T : ℕ} (hKT : K ≤ T) (imm : Bool)
    {c : ℝ≥0∞} (hc : ∀ n, 0 < n → c ≤ ∫⁻ t, hitP (chL K) lam n t ∂(treeLaw ν)) :
    c ≤ P {ω | {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite} := by
  set μ := (treeLaw ν).prod clkLaw with hμ
  have hm : ∀ n, MeasurableSet (hitEv (chL K) lam (n + 1)) := fun n =>
    measurableSet_hitEv (measurableSet_chL K) lam _
  set B : ℕ → Set (Tr × (Clk → ℕ → ℝ)) := fun n => ⋃ m, hitEv (chL K) lam (n + m + 1) with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n => MeasurableSet.iUnion fun m => hm _
  have hBa : Antitone B := by
    intro n n' hnn' z hz
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hz
    refine Set.mem_iUnion.2 ⟨n' - n + m, ?_⟩
    have : n + (n' - n + m) + 1 = n' + m + 1 := by omega
    rwa [this]
  have hBc : ∀ n, c ≤ μ (B n) := fun n => by
    refine (hc (n + 0 + 1) (by omega)).trans ?_
    rw [← measure_hitEv (measurableSet_chL K) lam _ ν]
    exact measure_mono (Set.subset_iUnion (fun m => hitEv (chL K) lam (n + m + 1)) 0)
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hBm n).nullMeasurableSet) hBa
    ⟨0, measure_ne_top _ _⟩
  have hge : c ≤ μ (⋂ n, B n) := ge_of_tendsto' hlim hBc
  refine hge.trans ?_
  have h1 : ∀ᵐ z ∂μ, z.2 ∈ goodClk := Measure.quasiMeasurePreserving_snd.ae ae_goodClk
  rw [← hZ.map_eq] at h1
  rw [← hZ.map_eq, Measure.map_apply_of_aemeasurable hZ.aemeasurable (MeasurableSet.iInter hBm)]
  refine measure_mono_ae ?_
  filter_upwards [ae_of_ae_map hZ.aemeasurable h1] with ω hω1 hω
  have hω' : ∀ n, ((fun v => ξ v ω : Tr), clkOf arrT recT ω) ∈ B n := Set.mem_iInter.1 hω
  change {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite
  intro hfin
  obtain ⟨M, hM⟩ := (hfin.image List.length).bddAbove
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hω' M)
  have hF : ∀ e, (.inl e : Clk) ∈ clocks (chL K) (M + m + 1) (fun v => ξ v ω) →
      inTree ξ T imm (esrc e) ω ∧ inTree ξ T imm (edst e) ω ∧
        (.inr (esrc e) : Clk) ∈ clocks (chL K) (M + m + 1) (fun v => ξ v ω) := by
    intro e he
    have h2 := (inr_of_inl he).2
    have h3 := (inr_of_inl he).1
    have h0 : ξ [] ω ≤ K := by
      obtain ⟨u, k, b⟩ := e
      have h4 := (inl_mem_clocks.1 he).2
      cases u with
      | nil => exact (mem_chL'.1 (h4.1 : k ∈ chL K fun v => ξ v ω)).1
      | cons i u => exact (mem_chL'.1 (h4.1 : i ∈ chL K fun v => ξ v ω)).1
    exact ⟨inTree_mono hKT (inTree_of_IsV h0 (inr_mem_clocks.1 h2).2),
      inTree_mono hKT (inTree_of_IsV h0 (inr_mem_clocks.1 h3).2), h2⟩
  obtain ⟨v, hv, hv'⟩ := everInfected_of_hitSet (tree := fun v ω => inTree ξ T imm v ω) hlam hF
    (by omega) hω1 hm
  have := hM ⟨v, hv', rfl⟩
  omega

end Surv

/-! ### The offspring law -/

section Law

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- The truncated first moment. -/
private noncomputable def M1 (ν : Measure ℕ) (K : ℕ) : ℝ≥0∞ :=
  ∫⁻ k, (if k ≤ K then (k : ℝ≥0∞) else 0) ∂ν

/-- The truncated second moment. -/
private noncomputable def M2 (ν : Measure ℕ) (K : ℕ) : ℝ≥0∞ :=
  ∫⁻ k, (if k ≤ K then (k : ℝ≥0∞) ^ 2 else 0) ∂ν

private lemma measurable_nat' {β : Type*} [MeasurableSpace β] (f : ℕ → β) : Measurable f :=
  measurable_from_nat

private lemma M1_eq (K : ℕ) : M1 ν K = ENNReal.ofReal (∑ j ∈ Finset.range K,
    (ν.real (Set.Ici (j + 1)) - ν.real (Set.Ici (K + 1)))) := by
  have h1 : ∀ k : ℕ, (if k ≤ K then (k : ℝ≥0∞) else 0) =
      ∑ j ∈ Finset.range K, (Set.Icc (j + 1) K).indicator (fun _ => 1) k := by
    intro k
    simp only [Set.indicator_apply, Set.mem_Icc]
    split_ifs with hk
    · simp only [hk, and_true]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have : (Finset.range K).filter (fun j => j + 1 ≤ k) = Finset.range k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]
    · simp [hk]
  rw [M1, lintegral_congr h1, lintegral_finsetSum _ fun _ _ => measurable_nat' _,
    ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [lintegral_indicator_const (MeasurableSet.of_discrete), one_mul]
    have h2 : Set.Icc (j + 1) K = Set.Ici (j + 1) \ Set.Ici (K + 1) := by
      ext k; simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Ici]; omega
    have h3 : Set.Ici (K + 1) ⊆ Set.Ici (j + 1) :=
      Set.Ici_subset_Ici.2 (by have := Finset.mem_range.1 hj; omega)
    rw [← measureReal_sdiff h3 MeasurableSet.of_discrete, ← h2, ofReal_measureReal]
  · intro j hj
    exact sub_nonneg.2 (measureReal_mono (Set.Ici_subset_Ici.2
      (by have := Finset.mem_range.1 hj; omega)))

private lemma M1_le_sum (K : ℕ) :
    M1 ν K ≤ ENNReal.ofReal (∑ j ∈ Finset.range K, ν.real (Set.Ici (j + 1))) := by
  rw [M1_eq]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ => sub_le_self _ measureReal_nonneg)

omit [IsProbabilityMeasure ν] in
private lemma M1_mono {K K' : ℕ} (h : K ≤ K') : M1 ν K ≤ M1 ν K' :=
  lintegral_mono fun k => by
    by_cases h1 : k ≤ K
    · simp [h1, h1.trans h]
    · simp [h1]

private lemma M1_ne_top (K : ℕ) : M1 ν K ≠ ⊤ := by rw [M1_eq]; exact ENNReal.ofReal_ne_top

private lemma M2_le (K : ℕ) : M2 ν K ≤ ENNReal.ofReal
    (∑ j ∈ Finset.range K, 2 * ((j : ℝ) + 1) * ν.real (Set.Ici (j + 1))) := by
  have h1 : ∀ k : ℕ, (if k ≤ K then (k : ℝ≥0∞) ^ 2 else 0) ≤
      ∑ j ∈ Finset.range K,
        (Set.Ici (j + 1)).indicator (fun _ => ENNReal.ofReal (2 * ((j : ℝ) + 1)))
        k := by
    intro k
    simp only [Set.indicator_apply, Set.mem_Ici]
    split_ifs with hk
    · have h2 : ∀ k : ℕ, (k : ℝ≥0∞) ^ 2 ≤
          ∑ j ∈ Finset.range k, ENNReal.ofReal (2 * ((j : ℝ) + 1)) := by
        intro k
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
        have h3 : (k : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((k : ℝ) ^ 2) := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
        rw [h3]
        refine ENNReal.ofReal_le_ofReal ?_
        induction k with
        | zero => simp
        | succ k ih =>
          have ih' := ih (by rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast])
          rw [Finset.sum_range_succ]; push_cast; nlinarith
      refine (h2 k).trans ?_
      have h4 : Finset.range k = (Finset.range K).filter fun j => j + 1 ≤ k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [h4, Finset.sum_filter]
    · exact bot_le
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_finsetSum _ fun _ _ => measurable_nat' _, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_indicator_const MeasurableSet.of_discrete,
      ENNReal.ofReal_mul (p := 2 * ((j : ℝ) + 1)) (by positivity), ofReal_measureReal]
  · intro j _; exact mul_nonneg (by positivity) measureReal_nonneg

/-- The tail of the offspring law is comparable to a power. -/
private lemma tail_bounds {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (h : Tendsto (fun k : ℕ => ν.real (Set.Ici k) / (c * (k : ℝ) ^ (-α))) atTop (𝓝 1)) :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ k : ℕ, 1 ≤ k →
      c1 * (k : ℝ) ^ (-α) ≤ ν.real (Set.Ici k) ∧ ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α) := by
  have h1 := h.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop 1))
  have hp : ∀ k : ℕ, 1 ≤ k → 0 < (k : ℝ) ^ (-α) := fun k hk =>
    Real.rpow_pos_of_pos (by exact_mod_cast hk) _
  have hk1 : ∀ k, k0 ≤ k → c / 2 * (k : ℝ) ^ (-α) ≤ ν.real (Set.Ici k) ∧
      ν.real (Set.Ici k) ≤ 2 * c * (k : ℝ) ^ (-α) := by
    intro k hk
    obtain ⟨⟨h2, h3⟩, h4⟩ := hk0 k hk
    have h5 := mul_pos hc (hp k h4)
    rw [le_div_iff₀ h5] at h2
    rw [div_le_iff₀ h5] at h3
    constructor <;> linarith
  have hk01 : 1 ≤ k0 := (hk0 k0 le_rfl).2
  have hG0 : 0 < ν.real (Set.Ici k0) :=
    lt_of_lt_of_le (mul_pos (by positivity) (hp k0 hk01)) (hk1 k0 le_rfl).1
  refine ⟨min (c / 2) (ν.real (Set.Ici k0)), max (2 * c) ((k0 : ℝ) ^ α), lt_min (by positivity) hG0,
    lt_max_of_lt_left (by positivity), fun k hk => ?_⟩
  have hkp := hp k hk
  by_cases hkk : k0 ≤ k
  · obtain ⟨h2, h3⟩ := hk1 k hkk
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hkp.le).trans h2,
      h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hkp.le)⟩
  · have hkk := (not_le.1 hkk).le
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    constructor
    · have h2 : (k : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk' (by linarith)
      calc _ ≤ ν.real (Set.Ici k0) * 1 :=
            mul_le_mul (min_le_right _ _) h2 hkp.le hG0.le
        _ ≤ _ := by rw [mul_one]; exact measureReal_mono (Set.Ici_subset_Ici.2 hkk)
    · have h2 : 1 ≤ (k0 : ℝ) ^ α * (k : ℝ) ^ (-α) := by
        rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, one_le_div (by positivity)]
        exact Real.rpow_le_rpow (by linarith) (by exact_mod_cast hkk) hα.le
      calc _ ≤ (1 : ℝ) := measureReal_le_one
        _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hkp.le)

private lemma rpow_step {β y h : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hy : 0 < y) (hh : -y ≤ h) :
    (y + h) ^ β ≤ y ^ β + β * h * y ^ (β - 1) := by
  have h1 : -1 ≤ h / y := by rw [le_div_iff₀ hy]; linarith
  have h2 := rpow_one_add_le_one_add_mul_self h1 hβ0 hβ1
  have h3 : y + h = y * (1 + h / y) := by field_simp
  rw [h3, Real.mul_rpow hy.le (by linarith), Real.rpow_sub_one hy.ne']
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hy.le β)
  refine h4.trans (le_of_eq ?_)
  field_simp

private lemma sum_rpow_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (K : ℕ) :
    ∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ (-α) ≤ (K : ℝ) ^ (1 - α) / (1 - α) := by
  have hβ : 0 < 1 - α := by linarith
  rw [le_div_iff₀ hβ]
  induction K with
  | zero => simp [Real.zero_rpow hβ.ne']
  | succ K ih =>
    have h := rpow_step (β := 1 - α) (y := (K : ℝ) + 1) (h := -1) hβ.le (by linarith)
      (by positivity) (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
                          linarith)
    rw [show (1 - α - 1 : ℝ) = -α by ring, show (K : ℝ) + 1 + -1 = K by ring] at h
    rw [Finset.sum_range_succ, add_mul]
    push_cast
    linarith

private lemma le_sum_rpow {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (K : ℕ) :
    ((K : ℝ) ^ (1 - α) - 1) / (1 - α) ≤ ∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ (-α) := by
  have hβ : 0 < 1 - α := by linarith
  have key : ((K : ℝ) + 1) ^ (1 - α) - 1 ≤
      (∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ (-α)) * (1 - α) := by
    induction K with
    | zero => simp
    | succ K ih =>
      have h := rpow_step (β := 1 - α) (y := (K : ℝ) + 1) (h := 1) hβ.le (by linarith)
        (by positivity) (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
                            linarith)
      rw [show (1 - α - 1 : ℝ) = -α by ring] at h
      rw [Finset.sum_range_succ, add_mul]
      push_cast
      linarith
  rw [div_le_iff₀ hβ]
  refine le_trans ?_ key
  have : (K : ℝ) ^ (1 - α) ≤ ((K : ℝ) + 1) ^ (1 - α) :=
    Real.rpow_le_rpow (Nat.cast_nonneg K) (by linarith) hβ.le
  linarith

private lemma M1_tendsto {α c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (h : Tendsto (fun k : ℕ => ν.real (Set.Ici k) / (c * (k : ℝ) ^ (-α))) atTop (𝓝 1)) :
    Tendsto (fun K : ℕ => (M1 ν K).toReal / (K : ℝ) ^ (1 - α)) atTop (𝓝 (c * α / (1 - α))) := by
  have hβ : 0 < 1 - α := by linarith
  set g : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ (-α) with hg
  have hg0 : ∀ j, 0 < g j := fun j => Real.rpow_pos_of_pos (by positivity) _
  have hKb : Tendsto (fun K : ℕ => (K : ℝ) ^ (1 - α)) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  have hKi : Tendsto (fun K : ℕ => ((K : ℝ) ^ (1 - α))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hKb
  -- the ratio of the tail and the power
  have hr : Tendsto (fun j : ℕ => ν.real (Set.Ici (j + 1)) / g j) atTop (𝓝 c) := by
    have h1 := ((h.comp (tendsto_add_atTop_nat 1)).const_mul c)
    rw [mul_one] at h1
    refine h1.congr fun j => ?_
    have := (hg0 j).ne'
    simp only [Function.comp, hg] at this ⊢
    push_cast
    field_simp
  have hS : Tendsto (fun K : ℕ => (∑ j ∈ Finset.range K, g j) / (K : ℝ) ^ (1 - α)) atTop
      (𝓝 (1 / (1 - α))) := by
    have h1 : Tendsto (fun K : ℕ => 1 / (1 - α) - 1 / (1 - α) * ((K : ℝ) ^ (1 - α))⁻¹) atTop
        (𝓝 (1 / (1 - α))) := by
      simpa using tendsto_const_nhds.sub (hKi.const_mul (1 / (1 - α)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have h2 := Real.rpow_pos_of_pos hK' (1 - α)
      rw [le_div_iff₀ h2]
      refine le_trans (le_of_eq ?_) (le_sum_rpow hα hα1 K)
      field_simp
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have h2 := Real.rpow_pos_of_pos hK' (1 - α)
      rw [div_le_iff₀ h2]
      refine (sum_rpow_le hα hα1 K).trans (le_of_eq ?_)
      ring
  have hSt : Tendsto (fun K : ℕ => ∑ j ∈ Finset.range K, g j) atTop atTop := by
    have h1 := hS.pos_mul_atTop (by positivity) hKb
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hK' (1 - α)).ne'
  have hT : Tendsto (fun K : ℕ => (∑ j ∈ Finset.range K, ν.real (Set.Ici (j + 1))) /
      (K : ℝ) ^ (1 - α)) atTop (𝓝 (c * (1 / (1 - α)))) := by
    have h1 : (fun j : ℕ => ν.real (Set.Ici (j + 1)) - c * g j) =o[atTop] g := by
      rw [Asymptotics.isLittleO_iff_tendsto fun j hj => absurd hj (hg0 j).ne']
      have h2 := hr.sub_const c
      rw [sub_self] at h2
      refine h2.congr fun j => ?_
      have := (hg0 j).ne'
      field_simp
    have h2 := h1.sum_range (fun j => (hg0 j).le) hSt
    have h3 := (h2.tendsto_div_nhds_zero.mul hS).add (hS.const_mul c)
    rw [zero_mul, zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have h4 := (Real.rpow_pos_of_pos hK' (1 - α)).ne'
    have h5 : (∑ j ∈ Finset.range K, g j) ≠ 0 :=
      (Finset.sum_pos (fun j _ => hg0 j) ⟨0, Finset.mem_range.2 hK⟩).ne'
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
    ring
  have hU : Tendsto (fun K : ℕ => (K : ℝ) * ν.real (Set.Ici (K + 1)) / (K : ℝ) ^ (1 - α)) atTop
      (𝓝 c) := by
    have h1 : Tendsto (fun K : ℕ => (1 + ((K : ℝ))⁻¹) ^ (-α)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun K : ℕ => 1 + ((K : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_inv_atTop_nhds_zero_nat
      have h3 := h2.rpow_const (p := -α) (Or.inl (by norm_num))
      simpa using h3
    have h2 := hr.mul h1
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have h3 : g K = (K : ℝ) ^ (-α) * (1 + ((K : ℝ))⁻¹) ^ (-α) := by
      rw [← Real.mul_rpow hK'.le (by positivity)]
      simp only [hg]; congr 1; field_simp
    have h4 : (K : ℝ) ^ (1 - α) = K * (K : ℝ) ^ (-α) := by
      rw [sub_eq_add_neg, Real.rpow_add hK', Real.rpow_one]
    have h5 := (Real.rpow_pos_of_pos hK' (-α)).ne'
    have h6 : (1 + ((K : ℝ))⁻¹) ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    rw [h3, h4]
    field_simp
  have hfin := hT.sub hU
  have e : c * (1 / (1 - α)) - c = c * α / (1 - α) := by field_simp; ring
  rw [e] at hfin
  refine hfin.congr fun K => ?_
  rw [M1_eq, ENNReal.toReal_ofReal]
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div]
  · exact Finset.sum_nonneg fun j hj => sub_nonneg.2 (measureReal_mono (Set.Ici_subset_Ici.2
      (by have := Finset.mem_range.1 hj; omega)))

omit [IsProbabilityMeasure ν] in
/-- The truncated first moments increase to the mean. -/
private lemma exists_M1_gt {a : ℝ≥0∞} (h : a < ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) : ∃ L, a < M1 ν L := by
  have h1 : Tendsto (fun K => M1 ν K) atTop (𝓝 (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun K => (measurable_nat' _).aemeasurable)
      (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ?_)
    · intro K K' hKK
      by_cases h1 : k ≤ K
      · simp [h1, h1.trans hKK]
      · simp [h1]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with K hK
      simp [hK]
  exact (h1.eventually (lt_mem_nhds h)).exists

end Law

/-! ### Integrals over random trees -/

section TreeInt

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- The law of the subtrees of the potential children of the root. -/
private noncomputable def forLaw (ν : Measure ℕ) : Measure (ℕ → Tr) :=
  Measure.infinitePi fun _ => treeLaw ν

private instance instProbForLaw : IsProbabilityMeasure (forLaw ν) := by
  unfold forLaw; infer_instance

private lemma lintegral_forLaw_prod {f : ℕ → Tr → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (s : Finset ℕ) : ∫⁻ g, ∏ i ∈ s, f i (g i) ∂(forLaw ν) =
      ∏ i ∈ s, ∫⁻ t, f i t ∂(treeLaw ν) := by
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := forLaw ν) s
    (fun i g => f i (g i)) (iIndepFun_infinitePi (P := fun _ : ℕ => treeLaw ν) hf)
    fun i => (hf i).comp (measurable_pi_apply i)
  rw [h]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 := measurePreserving_eval_infinitePi (fun _ : ℕ => treeLaw ν) i
  exact h2.lintegral_comp (hf i)

private lemma lintegral_forLaw_eval {f : Tr → ℝ≥0∞} (hf : Measurable f) (i : ℕ) :
    ∫⁻ g, f (g i) ∂(forLaw ν) = ∫⁻ t, f t ∂(treeLaw ν) := by
  simpa using lintegral_forLaw_prod (ν := ν) (f := fun _ => f) (fun _ => hf) {i}

private lemma lintegral_forLaw_sum {f : Tr → ℝ≥0∞} (hf : Measurable f) (k : ℕ) :
    ∫⁻ g, ∑ i ∈ Finset.range k, f (g i) ∂(forLaw ν) = k * ∫⁻ t, f t ∂(treeLaw ν) := by
  have hm : ∀ i : ℕ, Measurable fun g : ℕ → Tr => f (g i) := fun i =>
    hf.comp (measurable_pi_apply i)
  rw [lintegral_finsetSum _ fun i _ => hm i]
  simp [lintegral_forLaw_eval hf]

private lemma lintegral_forLaw_sq_le {f : Tr → ℝ≥0∞} (hf : Measurable f) (k : ℕ) :
    ∫⁻ g, (∑ i ∈ Finset.range k, f (g i)) ^ 2 ∂(forLaw ν) ≤
      k * ∫⁻ t, f t ^ 2 ∂(treeLaw ν) + (k : ℝ≥0∞) ^ 2 * (∫⁻ t, f t ∂(treeLaw ν)) ^ 2 := by
  have h1 : ∀ i j : ℕ, ∫⁻ g, f (g i) * f (g j) ∂(forLaw ν) ≤
      (if i = j then ∫⁻ t, f t ^ 2 ∂(treeLaw ν) else 0) + (∫⁻ t, f t ∂(treeLaw ν)) ^ 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      refine le_add_right (le_of_eq ?_)
      rw [← lintegral_forLaw_eval (hf.pow_const 2) i]
      exact lintegral_congr fun g => (sq _).symm
    · rw [ite_eq_right hij, zero_add]
      have h := lintegral_forLaw_prod (ν := ν) (f := fun _ => f) (fun _ => hf) {i, j}
      simp only [Finset.prod_pair hij] at h
      rw [h, sq]
  have h2 : ∀ g : ℕ → Tr, (∑ i ∈ Finset.range k, f (g i)) ^ 2 =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, f (g i) * f (g j) := fun g => by
    rw [sq, Finset.sum_mul_sum]
  have hm : ∀ i j : ℕ, Measurable fun g : ℕ → Tr => f (g i) * f (g j) := fun i j =>
    (hf.comp (measurable_pi_apply i)).mul (hf.comp (measurable_pi_apply j))
  rw [lintegral_congr h2,
    lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hm i j]
  calc _ ≤ ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        ((if i = j then ∫⁻ t, f t ^ 2 ∂(treeLaw ν) else 0) + (∫⁻ t, f t ∂(treeLaw ν)) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [lintegral_finsetSum _ fun j _ => hm i j]
        exact Finset.sum_le_sum fun j _ => h1 i j
    _ ≤ ∑ i ∈ Finset.range k, (∫⁻ t, f t ^ 2 ∂(treeLaw ν) +
          k * (∫⁻ t, f t ∂(treeLaw ν)) ^ 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hi]
        simp
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, sq (k : ℝ≥0∞), mul_assoc]

private lemma lintegral_tree {G : ℕ × (ℕ → Tr) → ℝ≥0∞} (hG : ∀ k, Measurable fun g => G (k, g)) :
    ∫⁻ t, G (t [], fun i => sub i t) ∂(treeLaw ν) = ∫⁻ k, ∫⁻ g, G (k, g) ∂(forLaw ν) ∂ν :=
  lintegral_treeLaw ν (measurable_from_prod_countable_right hG)

private lemma lintegral_tree_sum (p : ℕ → Prop) [DecidablePred p] {f : Tr → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ t, (if p (t []) then ∑ i ∈ Finset.range (t []), f (sub i t) else 0) ∂(treeLaw ν) =
      (∫⁻ k, (if p k then (k : ℝ≥0∞) else 0) ∂ν) * ∫⁻ t, f t ∂(treeLaw ν) := by
  rw [lintegral_tree (G := fun q => if p q.1 then ∑ i ∈ Finset.range q.1, f (q.2 i) else 0),
    ← lintegral_mul_const _ (measurable_nat' _)]
  · refine lintegral_congr fun k => ?_
    by_cases hk : p k
    · simp only [hk, ite_true]
      exact lintegral_forLaw_sum hf k
    · simp [hk]
  · intro k
    by_cases hk : p k
    · simp only [hk, ite_true]
      exact Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)
    · simp [hk]

private lemma lintegral_tree_prod (p : ℕ → Prop) [DecidablePred p] {f : Tr → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ t, (if p (t []) then ∏ i ∈ Finset.range (t []), f (sub i t) else 0) ∂(treeLaw ν) =
      ∫⁻ k, (if p k then (∫⁻ t, f t ∂(treeLaw ν)) ^ k else 0) ∂ν := by
  rw [lintegral_tree (G := fun q => if p q.1 then ∏ i ∈ Finset.range q.1, f (q.2 i) else 0)]
  · refine lintegral_congr fun k => ?_
    by_cases hk : p k
    · simp only [hk, ite_true]
      rw [lintegral_forLaw_prod (f := fun _ => f) fun _ => hf]
      simp
    · simp [hk]
  · intro k
    by_cases hk : p k
    · simp only [hk, ite_true]
      exact Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
    · simp [hk]

private lemma lintegral_tree_sum_w (a : ℕ → ℝ≥0∞) {f : Tr → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, a (t []) * ∑ i ∈ Finset.range (t []), f (sub i t) ∂(treeLaw ν) =
      (∫⁻ k, a k * k ∂ν) * ∫⁻ t, f t ∂(treeLaw ν) := by
  have hm : ∀ k : ℕ, Measurable fun g : ℕ → Tr => ∑ i ∈ Finset.range k, f (g i) := fun k =>
    Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)
  rw [lintegral_tree (G := fun q => a q.1 * ∑ i ∈ Finset.range q.1, f (q.2 i)) fun k =>
      (hm k).const_mul (a k), ← lintegral_mul_const _ (measurable_nat' _)]
  refine lintegral_congr fun k => ?_
  refine (lintegral_const_mul (a k) (hm k)).trans ?_
  rw [lintegral_forLaw_sum hf k, mul_assoc]

private lemma lintegral_tree_prod_w (a : ℕ → ℝ≥0∞) {f : Tr → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, a (t []) * ∏ i ∈ Finset.range (t []), f (sub i t) ∂(treeLaw ν) =
      ∫⁻ k, a k * (∫⁻ t, f t ∂(treeLaw ν)) ^ k ∂ν := by
  have hm : ∀ k : ℕ, Measurable fun g : ℕ → Tr => ∏ i ∈ Finset.range k, f (g i) := fun k =>
    Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
  rw [lintegral_tree (G := fun q => a q.1 * ∏ i ∈ Finset.range q.1, f (q.2 i)) fun k =>
      (hm k).const_mul (a k)]
  refine lintegral_congr fun k => ?_
  refine (lintegral_const_mul (a k) (hm k)).trans ?_
  rw [lintegral_forLaw_prod (f := fun _ => f) fun _ => hf]
  simp

private lemma lintegral_root (f : ℕ → ℝ≥0∞) :
    ∫⁻ t, f (t []) ∂(treeLaw ν) = ∫⁻ k, f k ∂ν := by
  have h := measurePreserving_eval_infinitePi (fun _ : List ℕ => ν) []
  exact h.lintegral_comp (measurable_nat' f)

omit [IsProbabilityMeasure ν] in
private lemma lintegral_ite_one (p : ℕ → Prop) [DecidablePred p] :
    ∫⁻ k, (if p k then (1 : ℝ≥0∞) else 0) ∂ν = ν {k | p k} := by
  rw [← lintegral_indicator_one MeasurableSet.of_discrete]
  exact lintegral_congr fun k => by simp [Set.indicator_apply]

private lemma measurable_sum_ch {ch : Tr → Finset ℕ} (hch : ∀ i, MeasurableSet {t | i ∈ ch t})
    {B : ℕ} (hB : ∀ t, ch t ⊆ Finset.range B) {f : ℕ → Tr → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable fun t => ∑ i ∈ ch t, f i t := by
  have h : (fun t => ∑ i ∈ ch t, f i t) =
      fun t => ∑ i ∈ Finset.range B, {t | i ∈ ch t}.indicator (f i) t := by
    funext t
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hB t h, h⟩, fun h => h.2⟩
  rw [h]
  exact Finset.measurable_sum _ fun i _ => (hf i).indicator (hch i)

private lemma chU_subset (T : ℕ) (t : Tr) : chU T t ⊆ Finset.range T := fun i hi => by
  have := mem_chU.1 hi
  exact Finset.mem_range.2 (this.2.trans_le this.1)

private lemma chL_subset (K : ℕ) (t : Tr) : chL K t ⊆ Finset.range K := fun i hi => by
  have := mem_chL'.1 hi
  exact Finset.mem_range.2 (this.2.1.trans_le this.1)

private lemma card_chU (T : ℕ) (t : Tr) : (chU T t).card = if t [] ≤ T then t [] else 0 := by
  unfold chU; split_ifs <;> simp

/-- An affine recursion with slope at most one half. -/
private lemma affine_rec {e : ℕ → ℝ≥0∞} {A q : ℝ≥0∞} (h0 : e 0 ≤ 1) (hq : q ≤ 2⁻¹)
    (h : ∀ n, e (n + 1) ≤ A + q * e n) (n : ℕ) : e n ≤ 2 * A + 2⁻¹ ^ n := by
  induction n with
  | zero => simpa using h0.trans le_add_self
  | succ n ih =>
    calc e (n + 1) ≤ A + 2⁻¹ * (2 * A + 2⁻¹ ^ n) :=
          (h n).trans (by gcongr)
      _ = 2 * A + 2⁻¹ ^ (n + 1) := by
          rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
            ← add_assoc, two_mul, pow_succ']

end TreeInt

/-! ### Expected upper bounds -/

section UpperInt

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

private lemma measurable_VI (T K : ℕ) (c : ℝ) (n : ℕ) : Measurable (VI (chU T) K c n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable fun t => ((chU T t).card : ℝ) := by
      simpa using measurable_sum_ch (measurableSet_chU T) (chU_subset T) (f := fun _ _ => 1)
        fun _ => measurable_const
    have h2 : MeasurableSet {t | K < (chU T t).card} := by
      have : {t | K < (chU T t).card} = {t | (K : ℝ) < (chU T t).card} := by ext t; simp
      rw [this]; exact measurableSet_lt measurable_const h1
    exact Measurable.ite h2 measurable_const
      ((measurable_sum_ch (measurableSet_chU T) (chU_subset T)
        fun i => ih.comp (measurable_sub i)).const_mul c)

private lemma VI_pt {T K n : ℕ} {c : ℝ} (hc : 0 ≤ c) {t : Tr} (ht : t [] ≤ K) :
    ENNReal.ofReal (VI (chU T) K c (n + 1) t) ≤ ENNReal.ofReal c *
      (if t [] ≤ K then ∑ i ∈ Finset.range (t []),
        ENNReal.ofReal (VI (chU T) K c n (sub i t)) else 0) := by
  have h1 : ¬ K < (chU T t).card := by rw [card_chU]; split_ifs <;> omega
  rw [VI, ite_eq_right h1, ENNReal.ofReal_mul hc, ite_eq_left ht]
  gcongr
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => VI_nonneg hc _ _]
  exact Finset.sum_le_sum_of_subset fun i hi => Finset.mem_range.2 (mem_chU.1 hi).2

/-- Trees whose root has at most `K` children. -/
private lemma VI_int_root {T K n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ t, (if t [] ≤ K then ENNReal.ofReal (VI (chU T) K c (n + 1) t) else 0) ∂(treeLaw ν) ≤
      ENNReal.ofReal c * M1 ν K * ∫⁻ t, ENNReal.ofReal (VI (chU T) K c n t) ∂(treeLaw ν) := by
  rw [mul_assoc, M1, ← lintegral_tree_sum (· ≤ K) (measurable_VI T K c n).ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  by_cases ht : t [] ≤ K
  · simpa only [ht, ite_true] using VI_pt (T := T) (n := n) hc ht
  · simp [ht]

private lemma VI_int {T K n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ t, ENNReal.ofReal (VI (chU T) K c (n + 1) t) ∂(treeLaw ν) ≤ ν (Set.Ioc K T) +
      ENNReal.ofReal c * M1 ν K * ∫⁻ t, ENNReal.ofReal (VI (chU T) K c n t) ∂(treeLaw ν) := by
  refine le_trans ?_ (add_le_add_right (VI_int_root (T := T) (n := n) hc) _)
  have h1 : ν (Set.Ioc K T) = ∫⁻ t : Tr, (if K < t [] ∧ t [] ≤ T then 1 else 0) ∂(treeLaw ν) := by
    rw [lintegral_root fun k => if K < k ∧ k ≤ T then 1 else 0, lintegral_ite_one]; rfl
  have hm1 : Measurable fun t : Tr => if K < t [] ∧ t [] ≤ T then (1 : ℝ≥0∞) else 0 :=
    (measurable_nat' fun k => if K < k ∧ k ≤ T then (1 : ℝ≥0∞) else 0).comp
      (measurable_pi_apply ([] : List ℕ))
  rw [h1, ← lintegral_add_left hm1]
  refine lintegral_mono fun t => ?_
  by_cases ht : t [] ≤ K
  · simp only [ht, ite_true]; exact le_add_self
  · by_cases hT : t [] ≤ T
    · simp only [ht, hT, not_le.1 ht, true_and, ite_true, ite_false, add_zero]
      rw [VI, card_chU, ite_eq_left hT, ite_eq_left (not_le.1 ht), ENNReal.ofReal_one]
    · simp only [ht, hT, and_false, ite_false, add_zero]
      have h2 : chU T t = ∅ := by simp [chU, hT]
      rw [VI, h2]; simp

/-- The expected first upper bound. -/
private lemma VI_int_le {T K : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : ENNReal.ofReal c * M1 ν K ≤ 2⁻¹)
    (n : ℕ) : ∫⁻ t, ENNReal.ofReal (VI (chU T) K c n t) ∂(treeLaw ν) ≤
      2 * ν (Set.Ioc K T) + 2⁻¹ ^ n :=
  affine_rec (e := fun n => ∫⁻ t, ENNReal.ofReal (VI (chU T) K c n t) ∂(treeLaw ν))
    (by simp [VI]) h (fun _ => VI_int hc) n

/-- The expected first upper bound when no vertex has more than `K` children. -/
private lemma VI_int_le_pow {T : ℕ} {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    ∫⁻ t, ENNReal.ofReal (VI (chU T) T c n t) ∂(treeLaw ν) ≤ (ENNReal.ofReal c * M1 ν T) ^ n := by
  induction n with
  | zero => simp [VI]
  | succ n ih =>
    refine (VI_int hc).trans ?_
    rw [Set.Ioc_self, measure_empty, zero_add, pow_succ']
    gcongr

private lemma measurable_nStar (T s0 : ℕ) : Measurable fun t => (nStar (chU T) s0 t : ℝ) := by
  classical
  have h1 : Measurable fun t => ((chU T t).card : ℝ) := by
    simpa using measurable_sum_ch (measurableSet_chU T) (chU_subset T) (f := fun _ _ => 1)
      fun _ => measurable_const
  have h2 : MeasurableSet {t | isStar (chU T) s0 t} := by
    have : {t | isStar (chU T) s0 t} = {t | (s0 : ℝ) < (chU T t).card} := by ext t; simp [isStar]
    rw [this]; exact measurableSet_lt measurable_const h1
  have h3 : (fun t => (nStar (chU T) s0 t : ℝ)) = fun t => ∑ i ∈ chU T t,
      (if isStar (chU T) s0 (sub i t) then (1 : ℝ) else 0) := by
    funext t; simp [nStar, Finset.sum_boole]
  rw [h3]
  exact measurable_sum_ch (measurableSet_chU T) (chU_subset T)
    (f := fun i t => if isStar (chU T) s0 (sub i t) then (1 : ℝ) else 0) fun i =>
      (Measurable.ite h2 measurable_const measurable_const).comp (measurable_sub i)

private lemma measurable_VII (T s0 Kc Ns : ℕ) (L : ℝ) (n : ℕ) :
    Measurable (VII (chU T) s0 Kc Ns L n) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable fun t => ((chU T t).card : ℝ) := by
      simpa using measurable_sum_ch (measurableSet_chU T) (chU_subset T) (f := fun _ _ => 1)
        fun _ => measurable_const
    have h2 : MeasurableSet {t | badT (chU T) s0 Kc Ns t} := by
      have : {t | badT (chU T) s0 Kc Ns t} = {t | (Kc : ℝ) < (chU T t).card} ∪
          {t | (Ns : ℝ) < (nStar (chU T) s0 t : ℝ)} := by ext t; simp [badT]
      rw [this]
      exact (measurableSet_lt measurable_const h1).union
        (measurableSet_lt measurable_const (measurable_nStar T s0))
    exact Measurable.ite h2 measurable_const
      ((measurable_sum_ch (measurableSet_chU T) (chU_subset T)
        fun i => ih.comp (measurable_sub i)).const_mul L)

/-- The probability of many stars among the children of a vertex. -/
private noncomputable def manyS (ν : Measure ℕ) (T s0 Kc Ns : ℕ) : ℝ≥0∞ :=
  ∫⁻ t, (if t [] ≤ Kc ∧ Ns < nStar (chU T) s0 t then 1 else 0) ∂(treeLaw ν)

private lemma manyS_le {T s0 Kc Ns : ℕ} {p : ℝ} (hp0 : 0 < p)
    (hp : ν (Set.Ioi s0) ≤ ENNReal.ofReal p) :
    manyS ν T s0 Kc Ns ≤ ENNReal.ofReal (Real.exp (2 * p * Kc - Ns)) := by
  classical
  set f : Tr → ℝ≥0∞ := fun t => if s0 < t [] then ENNReal.ofReal (Real.exp 1) else 1 with hf
  have hfm : Measurable f :=
    (measurable_nat' fun k => if s0 < k then ENNReal.ofReal (Real.exp 1) else 1).comp
      (measurable_pi_apply ([] : List ℕ))
  have hfi : ∫⁻ t, f t ∂(treeLaw ν) ≤ ENNReal.ofReal (Real.exp (2 * p)) := by
    calc ∫⁻ t, f t ∂(treeLaw ν) ≤ ∫⁻ t : Tr, (1 + ENNReal.ofReal 2 * if s0 < t [] then 1 else 0)
          ∂(treeLaw ν) := by
          refine lintegral_mono fun t => ?_
          by_cases h : s0 < t []
          · simp only [hf, h, ite_true, mul_one]
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_two]
            exact ENNReal.ofReal_le_ofReal (by have := Real.exp_one_lt_d9; linarith)
          · simp [hf, h]
      _ = 1 + ENNReal.ofReal 2 * ν (Set.Ioi s0) := by
          rw [lintegral_root fun k => 1 + ENNReal.ofReal 2 * if s0 < k then 1 else 0,
            lintegral_add_left measurable_const, lintegral_const_mul _ (measurable_nat' _),
            lintegral_ite_one]
          simp [Set.Ioi]
      _ ≤ 1 + ENNReal.ofReal 2 * ENNReal.ofReal p := by gcongr
      _ = ENNReal.ofReal (1 + 2 * p) := by
          rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by have := Real.add_one_le_exp (2 * p); linarith)
  have hpt : ∀ t : Tr, (if t [] ≤ Kc ∧ Ns < nStar (chU T) s0 t then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (Real.exp (-Ns)) *
        (if t [] ≤ Kc then ∏ i ∈ Finset.range (t []), f (sub i t) else 0) := by
    intro t
    by_cases h : t [] ≤ Kc ∧ Ns < nStar (chU T) s0 t
    · rw [ite_eq_left h, ite_eq_left h.1]
      set J := (chU T t).filter fun i => isStar (chU T) s0 (sub i t) with hJ
      have hJr : J ⊆ Finset.range (t []) := fun i hi =>
        Finset.mem_range.2 (mem_chU.1 (Finset.mem_filter.1 hi).1).2
      have hJc : J.card = nStar (chU T) s0 t := by simp [nStar, hJ]
      have hJf : ∀ i ∈ J, f (sub i t) = ENNReal.ofReal (Real.exp 1) := by
        intro i hi
        have h4 : s0 < (chU T (sub i t)).card := (Finset.mem_filter.1 hi).2
        rw [card_chU] at h4
        have : s0 < sub i t [] := by split_ifs at h4 <;> omega
        simp only [hf, this, ite_true]
      have h1f : ∀ t, 1 ≤ f t := by
        intro t; simp only [hf]; split_ifs
        · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp zero_le_one)
        · exact le_rfl
      have h2 : ENNReal.ofReal (Real.exp 1) ^ J.card ≤ ∏ i ∈ Finset.range (t []), f (sub i t) := by
        rw [← Finset.prod_const, ← Finset.prod_congr rfl hJf]
        exact Finset.prod_le_prod_of_subset_of_one_le hJr fun i _ _ => h1f _
      refine le_trans ?_ (mul_le_mul_right h2 _)
      rw [← ENNReal.ofReal_pow (Real.exp_pos 1).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_one, ← Real.exp_nat_mul, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have : (Ns : ℝ) < J.card := by rw [hJc]; exact_mod_cast h.2
      linarith
    · rw [ite_eq_right h]; exact bot_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tree_prod (· ≤ Kc) hfm,
    show 2 * p * Kc - Ns = -Ns + 2 * p * Kc by ring, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  calc _ ≤ ∫⁻ _ : ℕ, ENNReal.ofReal (Real.exp (2 * p * Kc)) ∂ν := by
        refine lintegral_mono fun k => ?_
        by_cases hk : k ≤ Kc
        · simp only [hk, ite_true]
          refine (pow_le_pow_left' hfi k).trans ?_
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have : (k : ℝ) ≤ Kc := by exact_mod_cast hk
          nlinarith
        · simp [hk]
    _ = _ := by simp

private lemma VII_int_root {T s0 Kc Ns n : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ t, (if t [] ≤ Kc then ENNReal.ofReal (VII (chU T) s0 Kc Ns L (n + 1) t) else 0)
      ∂(treeLaw ν) ≤ manyS ν T s0 Kc Ns + ENNReal.ofReal L * M1 ν Kc *
        ∫⁻ t, ENNReal.ofReal (VII (chU T) s0 Kc Ns L n t) ∂(treeLaw ν) := by
  have hm := (measurable_VII T s0 Kc Ns L n).ennreal_ofReal
  have hm2 : Measurable fun t : Tr => ENNReal.ofReal L * (if t [] ≤ Kc then
      ∑ i ∈ Finset.range (t []), ENNReal.ofReal (VII (chU T) s0 Kc Ns L n (sub i t)) else 0) := by
    have h1 : Measurable fun q : ℕ × (ℕ → Tr) => ENNReal.ofReal L * (if q.1 ≤ Kc then
        ∑ i ∈ Finset.range q.1, ENNReal.ofReal (VII (chU T) s0 Kc Ns L n (q.2 i)) else 0) := by
      refine measurable_from_prod_countable_right fun k => ?_
      by_cases hk : k ≤ Kc
      · simp only [hk, ite_true]
        exact (Finset.measurable_sum _ fun i _ => hm.comp (measurable_pi_apply i)).const_mul _
      · simp [hk]
    exact h1.comp ((measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_sub i))
  rw [mul_assoc, M1, ← lintegral_tree_sum (· ≤ Kc) hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, manyS, ← lintegral_add_right _ hm2]
  refine lintegral_mono fun t => ?_
  by_cases ht : t [] ≤ Kc
  · simp only [ht, ite_true, true_and]
    by_cases hN : Ns < nStar (chU T) s0 t
    · have hb : badT (chU T) s0 Kc Ns t := Or.inr hN
      rw [VII, ite_eq_left hb, ite_eq_left hN, ENNReal.ofReal_one]
      exact le_self_add
    · have hb : ¬ badT (chU T) s0 Kc Ns t := by
        rintro (h | h)
        · rw [card_chU] at h; split_ifs at h <;> omega
        · exact hN h
      rw [VII, ite_eq_right hb, ite_eq_right hN, zero_add, ENNReal.ofReal_mul hL]
      gcongr
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => VII_nonneg hL _ _]
      exact Finset.sum_le_sum_of_subset fun i hi => Finset.mem_range.2 (mem_chU.1 hi).2
  · simp [ht]

private lemma VII_int {T s0 Kc Ns n : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ t, ENNReal.ofReal (VII (chU T) s0 Kc Ns L (n + 1) t) ∂(treeLaw ν) ≤
      (ν (Set.Ioc Kc T) + manyS ν T s0 Kc Ns) + ENNReal.ofReal L * M1 ν Kc *
        ∫⁻ t, ENNReal.ofReal (VII (chU T) s0 Kc Ns L n t) ∂(treeLaw ν) := by
  rw [add_assoc]
  refine le_trans ?_ (add_le_add_right (VII_int_root (T := T) (n := n) hL) _)
  have h1 : ν (Set.Ioc Kc T) = ∫⁻ t : Tr, (if Kc < t [] ∧ t [] ≤ T then 1 else 0)
      ∂(treeLaw ν) := by
    rw [lintegral_root fun k => if Kc < k ∧ k ≤ T then 1 else 0, lintegral_ite_one]; rfl
  have hm1 : Measurable fun t : Tr => if Kc < t [] ∧ t [] ≤ T then (1 : ℝ≥0∞) else 0 :=
    (measurable_nat' fun k => if Kc < k ∧ k ≤ T then (1 : ℝ≥0∞) else 0).comp
      (measurable_pi_apply ([] : List ℕ))
  rw [h1, ← lintegral_add_left hm1]
  refine lintegral_mono fun t => ?_
  by_cases ht : t [] ≤ Kc
  · simp only [ht, ite_true]; exact le_add_self
  · by_cases hT : t [] ≤ T
    · simp only [ht, hT, not_le.1 ht, and_self, ite_true, ite_false, add_zero]
      have hb : badT (chU T) s0 Kc Ns t :=
        Or.inl (by rw [card_chU, ite_eq_left hT]; exact not_le.1 ht)
      rw [VII, ite_eq_left hb, ENNReal.ofReal_one]
    · have h2 : chU T t = ∅ := by simp [chU, hT]
      have hb : ¬ badT (chU T) s0 Kc Ns t := by simp [badT, nStar, h2]
      rw [VII, ite_eq_right hb, h2]; simp

/-- The expected second upper bound. -/
private lemma VII_int_le {T s0 Kc Ns : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (h : ENNReal.ofReal L * M1 ν Kc ≤ 2⁻¹) (n : ℕ) :
    ∫⁻ t, ENNReal.ofReal (VII (chU T) s0 Kc Ns L n t) ∂(treeLaw ν) ≤
      2 * (ν (Set.Ioc Kc T) + manyS ν T s0 Kc Ns) + 2⁻¹ ^ n :=
  affine_rec (e := fun n => ∫⁻ t, ENNReal.ofReal (VII (chU T) s0 Kc Ns L n t) ∂(treeLaw ν))
    (by simp [VII]) h (fun _ => VII_int hL) n

end UpperInt

/-! ### Expected upper bounds for trees with few stars -/

section FewInt

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- The mean of the offspring law. -/
private noncomputable def mn (ν : Measure ℕ) : ℝ≥0∞ := ∫⁻ k, (k : ℝ≥0∞) ∂ν

private lemma lintegral_tree_sum_all {f : Tr → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, ∑ i ∈ Finset.range (t []), f (sub i t) ∂(treeLaw ν) =
      mn ν * ∫⁻ t, f t ∂(treeLaw ν) := by
  simpa [mn] using lintegral_tree_sum_w (ν := ν) (fun _ => 1) hf

private lemma measurable_card_chU (T : ℕ) : Measurable fun t => ((chU T t).card : ℝ) := by
  simpa using measurable_sum_ch (measurableSet_chU T) (chU_subset T) (f := fun _ _ => 1)
    fun _ => measurable_const

private lemma measurableSet_isStar (T s0 : ℕ) : MeasurableSet {t | isStar (chU T) s0 t} := by
  have : {t | isStar (chU T) s0 t} = {t | (s0 : ℝ) < (chU T t).card} := by ext t; simp [isStar]
  rw [this]; exact measurableSet_lt measurable_const (measurable_card_chU T)

private lemma measurable_Zn (T n : ℕ) : Measurable (Zn (chU T) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_sum_ch (measurableSet_chU T) (chU_subset T)
      fun i => ih.comp (measurable_sub i)

private lemma measurable_Nst (T s0 n : ℕ) : Measurable (Nst (chU T) s0 n) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (Measurable.ite (measurableSet_isStar T s0) measurable_const measurable_const).add
      (measurable_sum_ch (measurableSet_chU T) (chU_subset T)
        fun i => ih.comp (measurable_sub i))

private lemma ofReal_sum_chU_le {T : ℕ} {f : Tr → ℝ} (hf : ∀ t, 0 ≤ f t) (t : Tr) :
    ENNReal.ofReal (∑ i ∈ chU T t, f (sub i t)) ≤
      ∑ i ∈ Finset.range (t []), ENNReal.ofReal (f (sub i t)) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hf _]
  exact Finset.sum_le_sum_of_subset fun i hi => Finset.mem_range.2 (mem_chU.1 hi).2

private lemma Zn_int_le (T n : ℕ) :
    ∫⁻ t, ENNReal.ofReal (Zn (chU T) n t) ∂(treeLaw ν) ≤ mn ν ^ n := by
  induction n with
  | zero => simp [Zn]
  | succ n ih =>
    refine (lintegral_mono fun t => ofReal_sum_chU_le (Zn_nonneg _ n) t).trans ?_
    rw [lintegral_tree_sum_all (measurable_Zn T n).ennreal_ofReal, pow_succ']
    gcongr

private lemma isStar_chU {T s0 : ℕ} {t : Tr} (h : isStar (chU T) s0 t) : s0 < t [] := by
  have h4 : s0 < (chU T t).card := h
  rw [card_chU] at h4
  split_ifs at h4 <;> omega

private lemma Nst_int_le (T s0 n : ℕ) :
    ∫⁻ t, ENNReal.ofReal (Nst (chU T) s0 n t) ∂(treeLaw ν) ≤
      ν (Set.Ioi s0) * (mn ν + 1) ^ n := by
  classical
  induction n with
  | zero => simp [Nst]
  | succ n ih =>
    have h1 : ∀ t : Tr, ENNReal.ofReal (Nst (chU T) s0 (n + 1) t) ≤
        (if s0 < t [] then 1 else 0) +
          ∑ i ∈ Finset.range (t []), ENNReal.ofReal (Nst (chU T) s0 n (sub i t)) := by
      intro t
      rw [Nst, ENNReal.ofReal_add (by split_ifs <;> simp)
        (Finset.sum_nonneg fun i _ => Nst_nonneg _ _ _ _)]
      refine add_le_add ?_ (ofReal_sum_chU_le (Nst_nonneg _ _ n) t)
      by_cases h : isStar (chU T) s0 t
      · rw [ite_eq_left h, ite_eq_left (isStar_chU h), ENNReal.ofReal_one]
      · rw [ite_eq_right h, ENNReal.ofReal_zero]; exact bot_le
    have hm1 : Measurable fun t : Tr => if s0 < t [] then (1 : ℝ≥0∞) else 0 :=
      (measurable_nat' fun k => if s0 < k then (1 : ℝ≥0∞) else 0).comp
        (measurable_pi_apply ([] : List ℕ))
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_left hm1, lintegral_root fun k => if s0 < k then 1 else 0, lintegral_ite_one,
      lintegral_tree_sum_all (measurable_Nst T s0 n).ennreal_ofReal]
    have h2 : (1 : ℝ≥0∞) ≤ (mn ν + 1) ^ n := one_le_pow₀ le_add_self
    calc _ ≤ ν (Set.Ioi s0) * (mn ν + 1) ^ n + mn ν * (ν (Set.Ioi s0) * (mn ν + 1) ^ n) :=
          add_le_add (le_mul_of_one_le_right' h2) (mul_le_mul_right ih _)
      _ = _ := by rw [pow_succ]; ring

private lemma exp_le_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg h0]))).2
  nlinarith

/-- The exponential moment of the number of stars. -/
private lemma exp_Nst_int {T s0 : ℕ} {θ p m : ℝ} (hp0 : 0 ≤ p) (hm0 : 0 ≤ m)
    (hp : ν (Set.Ioi s0) ≤ ENNReal.ofReal p) (hm : mn ν ≤ ENNReal.ofReal m) (n : ℕ)
    (h : T * (3 * Real.exp θ * p * (2 * m + 1) ^ n) ≤ 1) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (θ * Nst (chU T) s0 n t)) ∂(treeLaw ν) ≤
      ENNReal.ofReal (1 + 3 * Real.exp θ * p * (2 * m + 1) ^ n) := by
  classical
  induction n with
  | zero =>
    simp only [Nst, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ,
      mul_one, pow_zero]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by have := Real.exp_pos θ; nlinarith [mul_nonneg this.le hp0])
  | succ n ih =>
    have he := Real.exp_pos θ
    have hpn : (0 : ℝ) < (2 * m + 1) ^ n := by positivity
    set F : ℝ := 3 * Real.exp θ * p * (2 * m + 1) ^ n with hF
    have hF0 : 0 ≤ F := by positivity
    have hFs : 3 * Real.exp θ * p * (2 * m + 1) ^ (n + 1) = F * (2 * m + 1) := by
      rw [hF, pow_succ]; ring
    rw [hFs] at h ⊢
    have hTF : (T : ℝ) * F ≤ 1 := by
      have : (T : ℝ) * F * 1 ≤ T * F * (2 * m + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have ih' := ih hTF
    set w : Tr → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (θ * Nst (chU T) s0 n t)) with hw
    have hwm : Measurable w :=
      (Real.measurable_exp.comp ((measurable_Nst T s0 n).const_mul θ)).ennreal_ofReal
    set a : ℕ → ℝ≥0∞ := fun k => if k ≤ T then
      (if s0 < k then ENNReal.ofReal (Real.exp θ) else 1) else 0 with ha
    have h1 : ∀ t : Tr, ENNReal.ofReal (Real.exp (θ * Nst (chU T) s0 (n + 1) t)) =
        (if T < t [] then 1 else 0) + a (t []) * ∏ i ∈ Finset.range (t []), w (sub i t) := by
      intro t
      by_cases ht : t [] ≤ T
      · have hc : chU T t = Finset.range (t []) := by simp [chU, ht]
        have hs : isStar (chU T) s0 t ↔ s0 < t [] := by simp [isStar, hc]
        rw [ite_eq_right (not_lt.2 ht), zero_add, Nst, hc, mul_add, Real.exp_add, Finset.mul_sum,
          Real.exp_sum, ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
        congr 1
        simp only [ha, ht, ite_true]
        by_cases h2 : s0 < t []
        · rw [ite_eq_left (hs.2 h2), ite_eq_left h2, mul_one]
        · rw [ite_eq_right fun h3 => h2 (hs.1 h3), ite_eq_right h2]; simp
      · have hc : chU T t = ∅ := by simp [chU, ht]
        have hs : ¬ isStar (chU T) s0 t := by simp [isStar, hc]
        rw [ite_eq_left (not_le.1 ht), Nst, ite_eq_right hs, hc]
        simp [ha, ht]
    have hm1 : Measurable fun t : Tr => if T < t [] then (1 : ℝ≥0∞) else 0 :=
      (measurable_nat' fun k => if T < k then (1 : ℝ≥0∞) else 0).comp
        (measurable_pi_apply ([] : List ℕ))
    rw [lintegral_congr h1, lintegral_add_left hm1, lintegral_root fun k => if T < k then 1 else 0,
      lintegral_tree_prod_w a hwm, ← lintegral_add_left (measurable_nat' _)]
    have h3 : ∀ k : ℕ, (if T < k then 1 else 0) + a k * (∫⁻ t, w t ∂(treeLaw ν)) ^ k ≤
        1 + (ENNReal.ofReal (2 * F) * k + ENNReal.ofReal (3 * Real.exp θ) *
          (if s0 < k then 1 else 0)) := by
      intro k
      by_cases hk : k ≤ T
      · have hkF : (k : ℝ) * F ≤ 1 :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hF0).trans hTF
        have hkF0 : 0 ≤ (k : ℝ) * F := by positivity
        have h4 : (∫⁻ t, w t ∂(treeLaw ν)) ^ k ≤ ENNReal.ofReal (1 + 2 * (k * F)) := by
          refine (pow_le_pow_left' ih' k).trans ?_
          rw [← ENNReal.ofReal_pow (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ (exp_le_two_mul hkF0 hkF))
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by positivity) (by have := Real.add_one_le_exp F; linarith) k
        simp only [ha, hk, not_lt.2 hk, ite_true, ite_false, zero_add]
        by_cases hs : s0 < k
        · simp only [hs, ite_true, mul_one]
          calc _ ≤ ENNReal.ofReal (Real.exp θ) * ENNReal.ofReal 3 :=
                mul_le_mul_right (h4.trans (ENNReal.ofReal_le_ofReal (by linarith))) _
            _ = ENNReal.ofReal (3 * Real.exp θ) := by
                rw [← ENNReal.ofReal_mul he.le, mul_comm]
            _ ≤ _ := le_add_self.trans le_add_self
        · simp only [hs, ite_false, mul_zero, add_zero, one_mul]
          refine h4.trans (le_of_eq ?_)
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
            show 2 * (k * F) = 2 * F * k by ring, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      · simp only [ha, hk, not_le.1 hk, ite_true, ite_false, zero_mul, add_zero]
        exact le_self_add
    refine (lintegral_mono h3).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_add_left (measurable_nat' _),
      lintegral_const_mul _ (measurable_nat' _), lintegral_const_mul _ (measurable_nat' _),
      lintegral_ite_one]
    simp only [lintegral_const, measure_univ, mul_one]
    calc _ ≤ 1 + (ENNReal.ofReal (2 * F) * ENNReal.ofReal m +
          ENNReal.ofReal (3 * Real.exp θ) * ENNReal.ofReal p) := by gcongr; exacts [hm, hp]
      _ = ENNReal.ofReal (1 + (2 * F * m + 3 * Real.exp θ * p)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 : 3 * Real.exp θ * p ≤ F := by
            rw [hF]
            exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
          nlinarith

/-- Many stars are unlikely. -/
private lemma Nst_tail {T s0 : ℕ} {θ p m : ℝ} (hp0 : 0 ≤ p) (hm0 : 0 ≤ m) (hθ : 0 ≤ θ)
    (hp : ν (Set.Ioi s0) ≤ ENNReal.ofReal p) (hm : mn ν ≤ ENNReal.ofReal m) (n k : ℕ)
    (h : T * (3 * Real.exp θ * p * (2 * m + 1) ^ n) ≤ 1)
    (h' : 3 * Real.exp θ * p * (2 * m + 1) ^ n ≤ 1) :
    treeLaw ν {t | (k : ℝ) < Nst (chU T) s0 n t} ≤ ENNReal.ofReal (2 * Real.exp (-(θ * k))) := by
  have h1 : ∀ t, {t | (k : ℝ) < Nst (chU T) s0 n t}.indicator (1 : Tr → ℝ≥0∞) t ≤
      ENNReal.ofReal (Real.exp (-(θ * k))) *
        ENNReal.ofReal (Real.exp (θ * Nst (chU T) s0 n t)) := by
    intro t
    by_cases ht : (k : ℝ) < Nst (chU T) s0 n t
    · rw [Set.indicator_of_mem (by exact ht), Pi.one_apply,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
    · rw [Set.indicator_of_notMem (by exact ht)]; exact bot_le
  rw [← lintegral_indicator_one (measurableSet_lt measurable_const (measurable_Nst T s0 n))]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm 2,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  exact (exp_Nst_int hp0 hm0 hp hm n h).trans (ENNReal.ofReal_le_ofReal (by linarith))

end FewInt

/-! ### Expected lower bound without stars -/

section LowerAInt

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

private lemma measurable_sA (K : ℕ) (m : ℝ) (n : ℕ) : Measurable (sA (chL K) m n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable fun t => ∑ i ∈ chL K t, sA (chL K) m n (sub i t) :=
      measurable_sum_ch (measurableSet_chL K) (chL_subset K) fun i => ih.comp (measurable_sub i)
    have h2 : sA (chL K) m (n + 1) = fun t => (m * ∑ i ∈ chL K t, sA (chL K) m n (sub i t)) /
        (1 + m * ∑ i ∈ chL K t, sA (chL K) m n (sub i t)) := by
      funext t; exact sA_succ _ _ _ _
    rw [h2]
    exact (h1.const_mul m).div ((h1.const_mul m).const_add 1)

/-- The first lower bound, on the trees whose root has at most `K` children. -/
private noncomputable def uA (K : ℕ) (m : ℝ) (n : ℕ) (t : Tr) : ℝ≥0∞ :=
  if t [] ≤ K then ENNReal.ofReal (sA (chL K) m n t) else 0

private lemma measurable_uA (K : ℕ) (m : ℝ) (n : ℕ) : Measurable (uA K m n) :=
  Measurable.ite (measurableSet_le (measurable_pi_apply _) measurable_const)
    (measurable_sA K m n).ennreal_ofReal measurable_const

private lemma uA_pt {K : ℕ} {m c : ℝ} (hm : 0 ≤ m) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) (t : Tr) :
    ENNReal.ofReal (c * m) *
        (if t [] ≤ K then ∑ i ∈ Finset.range (t []), uA K m n (sub i t) else 0) ≤
      uA K m (n + 1) t + ENNReal.ofReal (c * m) ^ 2 *
        (if t [] ≤ K then (∑ i ∈ Finset.range (t []), uA K m n (sub i t)) ^ 2 else 0) := by
  by_cases ht : t [] ≤ K
  · set s : ℝ := ∑ i ∈ chL K t, sA (chL K) m n (sub i t) with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => (sA_mem hm n _).1
    have h1 : ∑ i ∈ Finset.range (t []), uA K m n (sub i t) = ENNReal.ofReal s := by
      rw [hs, ENNReal.ofReal_sum_of_nonneg fun i _ => (sA_mem hm n _).1]
      have h2 : chL K t = (Finset.range (t [])).filter fun i => t [i] ≤ K := by simp [chL, ht]
      rw [h2, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => rfl
    have h3 : uA K m (n + 1) t = ENNReal.ofReal (m * s / (1 + m * s)) := by
      rw [uA, ite_eq_left ht, sA_succ]
    rw [ite_eq_left ht, ite_eq_left ht, h1, h3, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hs0,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set x := m * s with hx
    have hx0 : 0 ≤ x := by positivity
    have e1 : c * m * s = c * x := by rw [hx]; ring
    have e2 : (c * m) ^ 2 * s ^ 2 = (c * x) ^ 2 := by rw [hx]; ring
    rw [e1, e2, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    set y := c * x with hy
    have hyx : y ≤ x := by rw [hy]; nlinarith
    have hy0 : 0 ≤ y := by positivity
    rcases le_total y 1 with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 hyx) (sub_nonneg.2 h), mul_nonneg (sq_nonneg y) hx0]
    · nlinarith [mul_nonneg hy0 (sub_nonneg.2 h), mul_nonneg (mul_nonneg hy0 (sub_nonneg.2 h)) hx0]
  · simp [ht]

private lemma uA_le_one {K : ℕ} {m : ℝ} (hm : 0 ≤ m) (n : ℕ) (t : Tr) : uA K m n t ≤ 1 := by
  unfold uA; split_ifs
  · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (sA_mem hm n t).2
  · exact bot_le

private lemma uA_int {K : ℕ} {m c : ℝ} (hm : 0 ≤ m) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) :
    ENNReal.ofReal (c * m) * (M1 ν K * ∫⁻ t, uA K m n t ∂(treeLaw ν)) ≤
      ∫⁻ t, uA K m (n + 1) t ∂(treeLaw ν) + ENNReal.ofReal (c * m) ^ 2 *
        (M1 ν K * ∫⁻ t, uA K m n t ∂(treeLaw ν) +
          M2 ν K * (∫⁻ t, uA K m n t ∂(treeLaw ν)) ^ 2) := by
  have hu := measurable_uA K m n
  have h1 := lintegral_mono (μ := treeLaw ν) (uA_pt (K := K) hm hc0 hc1 n)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (measurable_uA K m (n + 1)),
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    lintegral_tree_sum (· ≤ K) hu] at h1
  refine h1.trans (add_le_add_right (mul_le_mul_right ?_ _) _)
  have h2 : ∀ k : ℕ, Measurable fun g : ℕ → Tr =>
      if k ≤ K then (∑ i ∈ Finset.range k, uA K m n (g i)) ^ 2 else 0 := by
    intro k
    by_cases hk : k ≤ K
    · simp only [hk, ite_true]
      exact (Finset.measurable_sum _ fun i _ => hu.comp (measurable_pi_apply i)).pow_const 2
    · simp [hk]
  rw [lintegral_tree
    (G := fun q => if q.1 ≤ K then (∑ i ∈ Finset.range q.1, uA K m n (q.2 i)) ^ 2 else 0) h2]
  have h3 : ∫⁻ t, uA K m n t ^ 2 ∂(treeLaw ν) ≤ ∫⁻ t, uA K m n t ∂(treeLaw ν) := by
    refine lintegral_mono fun t => ?_
    rw [sq]
    exact mul_le_of_le_one_left' (uA_le_one hm n t)
  calc _ ≤ ∫⁻ k : ℕ, ((if k ≤ K then (k : ℝ≥0∞) else 0) * ∫⁻ t, uA K m n t ∂(treeLaw ν) +
        (if k ≤ K then (k : ℝ≥0∞) ^ 2 else 0) * (∫⁻ t, uA K m n t ∂(treeLaw ν)) ^ 2) ∂ν := by
        refine lintegral_mono fun k => ?_
        by_cases hk : k ≤ K
        · simp only [hk, ite_true]
          exact (lintegral_forLaw_sq_le hu k).trans (by gcongr)
        · simp [hk]
    _ = _ := by
        rw [lintegral_add_left (measurable_nat' _), lintegral_mul_const _ (measurable_nat' _),
          lintegral_mul_const _ (measurable_nat' _)]
        rfl

private lemma M2_ne_top (K : ℕ) : M2 ν K ≠ ⊤ := ((M2_le K).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Expected lower bound without stars.** -/
private lemma le_hitP_int_A {lam : ℝ} (hlam : 0 < lam) {K : ℕ} {m θ : ℝ} (hm : m = lam / (1 + lam))
    (hθ : 0 < θ) (h0 : ENNReal.ofReal θ ≤ ν (Set.Iic K))
    (h : 1 ≤ m * (M1 ν K).toReal * (1 - m) - m ^ 2 * (M2 ν K).toReal * θ) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal θ ≤ ∫⁻ t, hitP (chL K) lam n t ∂(treeLaw ν) := by
  have hm0 : 0 < m := by rw [hm]; positivity
  have key : ∀ n, ENNReal.ofReal θ ≤ ∫⁻ t, uA K m n t ∂(treeLaw ν) := by
    intro n
    induction n with
    | zero =>
      refine h0.trans (le_of_eq ?_)
      have : ∀ t : Tr, uA K m 0 t = if t [] ≤ K then 1 else 0 := fun t => by simp [uA, sA]
      rw [lintegral_congr this, lintegral_root fun k => if k ≤ K then 1 else 0, lintegral_ite_one]
      rfl
    | succ n ih =>
      have hfin : ∀ n, ∫⁻ t, uA K m n t ∂(treeLaw ν) ≠ ⊤ := fun n =>
        ((lintegral_mono fun t => uA_le_one hm0.le n t).trans_lt (by simp)).ne
      set e := (∫⁻ t, uA K m n t ∂(treeLaw ν)).toReal with he
      set e' := (∫⁻ t, uA K m (n + 1) t ∂(treeLaw ν)).toReal with he'
      have hee : ∫⁻ t, uA K m n t ∂(treeLaw ν) = ENNReal.ofReal e :=
        (ENNReal.ofReal_toReal (hfin n)).symm
      have hee' : ∫⁻ t, uA K m (n + 1) t ∂(treeLaw ν) = ENNReal.ofReal e' :=
        (ENNReal.ofReal_toReal (hfin (n + 1))).symm
      have he0 : θ ≤ e := (ENNReal.ofReal_le_iff_le_toReal (hfin n)).1 ih
      have hepos : 0 < e := hθ.trans_le he0
      have he'0 : 0 ≤ e' := ENNReal.toReal_nonneg
      set c := θ / e with hc
      have hc0 : 0 < c := by positivity
      have hc1 : c ≤ 1 := (div_le_one hepos).2 he0
      have hce : c * e = θ := div_mul_cancel₀ _ hepos.ne'
      have hr := uA_int (ν := ν) (K := K) hm0.le hc0.le hc1 n
      set μ1 := (M1 ν K).toReal with hμ1
      set μ2 := (M2 ν K).toReal with hμ2
      have hμ10 : 0 ≤ μ1 := ENNReal.toReal_nonneg
      have hμ20 : 0 ≤ μ2 := ENNReal.toReal_nonneg
      rw [hee, hee', ← ENNReal.ofReal_toReal (M1_ne_top (ν := ν) K), ← hμ1,
        ← ENNReal.ofReal_toReal (M2_ne_top (ν := ν) K), ← hμ2, ← ENNReal.ofReal_mul hμ10,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_pow hepos.le, ← ENNReal.ofReal_mul hμ20,
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hr
      rw [hee']
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : c * m * (μ1 * e) = θ * (m * μ1) := by rw [← hce]; ring
      have e2 : (c * m) ^ 2 * (μ1 * e + μ2 * e ^ 2) =
          c * (θ * m ^ 2 * μ1) + m ^ 2 * μ2 * θ ^ 2 := by
        rw [← hce]; ring
      rw [e1, e2] at hr
      have h3 : c * (θ * m ^ 2 * μ1) ≤ θ * m ^ 2 * μ1 := by
        have : 0 ≤ θ * m ^ 2 * μ1 := by positivity
        nlinarith
      nlinarith
  refine (key n).trans (lintegral_mono fun t => ?_)
  unfold uA
  split_ifs
  · rw [hm]; exact sA_le_hitP hlam hn t
  · exact bot_le

end LowerAInt

/-! ### The probability of good trees -/

section GoodInt

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

private lemma measurable_root : Measurable fun t : Tr => t [] :=
  measurable_pi_apply ([] : List ℕ)

private lemma measurableSet_LPr {G : Tr → Prop} (hG : MeasurableSet {t | G t}) (L r : ℕ) :
    MeasurableSet {t | LPr G L r t} := by
  induction r with
  | zero => exact hG
  | succ r ih =>
    have : {t | LPr G L (r + 1) t} = {t : Tr | t [] ≤ L} ∩
        ⋃ i : ℕ, {t : Tr | i < t []} ∩ sub i ⁻¹' {t | LPr G L r t} := by
      ext t
      simp only [LPr, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage]
    rw [this]
    exact (measurableSet_le measurable_root measurable_const).inter (MeasurableSet.iUnion fun i =>
      (measurableSet_lt measurable_const measurable_root).inter (measurable_sub i ih))

private lemma measurableSet_Good (K0 K L r m : ℕ) : MeasurableSet {t | Good K0 K L r m t} := by
  have h0 : MeasurableSet {t : Tr | K0 ≤ t [] ∧ t [] ≤ K} :=
    (measurableSet_le measurable_const measurable_root).inter
      (measurableSet_le measurable_root measurable_const)
  induction m with
  | zero => exact h0
  | succ m ih =>
    have h1 : Measurable fun t => ((chL K t).card : ℝ) := by
      simpa using measurable_sum_ch (measurableSet_chL K) (chL_subset K) (f := fun _ _ => 1)
        fun _ => measurable_const
    have h2 : MeasurableSet {t | K0 ≤ 2 * (chL K t).card} := by
      have : {t | K0 ≤ 2 * (chL K t).card} = {t | (K0 : ℝ) ≤ 2 * ((chL K t).card : ℝ)} := by
        ext t
        simp only [Set.mem_ofPred_eq]
        exact_mod_cast Iff.rfl
      rw [this]; exact measurableSet_le measurable_const (h1.const_mul 2)
    have h3 : MeasurableSet {t : Tr | ∃ J ⊆ Finset.range (t []), J.card = 8 ∧
        ∀ j ∈ J, LPr (Good K0 K L r m) L r (sub j t)} := by
      have : {t : Tr | ∃ J ⊆ Finset.range (t []), J.card = 8 ∧
          ∀ j ∈ J, LPr (Good K0 K L r m) L r (sub j t)} = ⋃ J : Finset ℕ,
          {t : Tr | J ⊆ Finset.range (t [])} ∩ ({_t : Tr | J.card = 8} ∩
            ⋂ j ∈ J, sub j ⁻¹' {t | LPr (Good K0 K L r m) L r t}) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_preimage]
      rw [this]
      refine MeasurableSet.iUnion fun J => MeasurableSet.inter ?_ ((MeasurableSet.const _).inter
        (Finset.measurableSet_biInter _ fun j _ => measurable_sub j (measurableSet_LPr ih L r)))
      exact measurable_root (MeasurableSet.of_discrete (s := {k : ℕ | J ⊆ Finset.range k}))
    exact h0.inter (h2.inter h3)

private lemma one_sub_pow_le {u v : ℝ} (hv0 : 0 ≤ v) (hvu : v ≤ u) (hu1 : u ≤ 1) {k L : ℕ}
    (hk : k ≤ L) : (1 - u) ^ k ≤ 1 - k * v + k * (L * v ^ 2) := by
  have h1 : (1 - u) ^ k ≤ (1 - v) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  have h2 : (1 - v) ^ k ≤ Real.exp (-(k * v)) := by
    rw [show -(k * v) = k * (-v) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-v); linarith) k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkL : (k : ℝ) ≤ L := by exact_mod_cast hk
  have h3 : (k * v) ^ 2 ≤ k * (L * v ^ 2) := by
    have : (k : ℝ) * v ^ 2 * k ≤ k * v ^ 2 * L := mul_le_mul_of_nonneg_left hkL (by positivity)
    nlinarith
  rcases le_total ((k : ℝ) * v) 1 with h | h
  · have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -(k * v))
      (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact h))).2
    nlinarith
  · have h4 : (1 - v) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith

/-- One more vertex on the path to a good tree. -/
private lemma LPr_step {G : Tr → Prop} (hG : MeasurableSet {t | G t}) {L r : ℕ} {η κ : ℝ}
    (hη : 0 < η) (hμ : 1 + 2 * η ≤ (M1 ν L).toReal) (hκL : (1 + 2 * η) * (L * κ) ≤ η)
    {v : ℝ} (hv0 : 0 ≤ v) (hvκ : v ≤ κ) (hv : v ≤ (treeLaw ν).real {t | LPr G L r t}) :
    (1 + η) * v ≤ (treeLaw ν).real {t | LPr G L (r + 1) t} := by
  classical
  set S : Set Tr := {t | LPr G L r t} with hS
  have hSm : MeasurableSet S := measurableSet_LPr hG L r
  have hS'm : MeasurableSet {t | LPr G L (r + 1) t} := measurableSet_LPr hG L (r + 1)
  set u := (treeLaw ν).real S with hu
  have hu1 : u ≤ 1 := measureReal_le_one
  set f : Tr → ℝ≥0∞ := Sᶜ.indicator 1 with hf
  have hfm : Measurable f := measurable_one.indicator hSm.compl
  have hfi : ∫⁻ t, f t ∂(treeLaw ν) = ENNReal.ofReal (1 - u) := by
    rw [hf, lintegral_indicator_one hSm.compl, ← ofReal_measureReal,
      probReal_compl_eq_one_sub hSm]
  have h1 : ∀ t : Tr, (if t [] ≤ L then (1 : ℝ≥0∞) else 0) ≤
      {t | LPr G L (r + 1) t}.indicator 1 t +
        (if t [] ≤ L then ∏ i ∈ Finset.range (t []), f (sub i t) else 0) := by
    intro t
    by_cases ht : t [] ≤ L
    · by_cases h2 : ∃ i < t [], LPr G L r (sub i t)
      · rw [Set.indicator_of_mem (show t ∈ {t | LPr G L (r + 1) t} from ⟨ht, h2⟩), ite_eq_left ht]
        exact le_self_add
      · push Not at h2
        rw [ite_eq_left ht, ite_eq_left ht, Finset.prod_eq_one fun i hi => ?_]
        · exact le_add_self
        · exact Set.indicator_of_mem (show sub i t ∈ Sᶜ from h2 i (Finset.mem_range.1 hi)) _
    · simp [ht]
  have h2 := lintegral_mono (μ := treeLaw ν) h1
  rw [lintegral_root fun k => if k ≤ L then 1 else 0,
    lintegral_add_left (measurable_one.indicator hS'm), lintegral_indicator_one hS'm,
    lintegral_tree_prod (· ≤ L) hfm, hfi] at h2
  set I := ∫⁻ k, (if k ≤ L then ENNReal.ofReal (1 - u) ^ k else 0) ∂ν with hI
  have h3 : ENNReal.ofReal v * M1 ν L + I ≤ ∫⁻ k, (if k ≤ L then (1 : ℝ≥0∞) else 0) ∂ν +
      ENNReal.ofReal (L * v ^ 2) * M1 ν L := by
    rw [hI, M1, ← lintegral_const_mul _ (measurable_nat' _),
      ← lintegral_const_mul _ (measurable_nat' _),
      ← lintegral_add_left (measurable_nat' _), ← lintegral_add_left (measurable_nat' _)]
    refine lintegral_mono fun k => ?_
    by_cases hk : k ≤ L
    · simp only [hk, ite_true]
      have hk1 : (0 : ℝ) ≤ 1 - u := by linarith
      rw [← ENNReal.ofReal_pow hk1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hv0,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add zero_le_one (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := one_sub_pow_le hv0 hv hu1 hk
      nlinarith
    · simp [hk]
  have hIfin : I ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_
    calc I ≤ ∫⁻ _ : ℕ, 1 ∂ν := by
          refine lintegral_mono fun k => ?_
          by_cases hk : k ≤ L
          · simp only [hk, ite_true]
            refine pow_le_one' ?_ k
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by have : 0 ≤ u := measureReal_nonneg
                                               linarith)
          · simp [hk]
      _ = 1 := by simp
  have h4 : ENNReal.ofReal v * M1 ν L ≤ treeLaw ν {t | LPr G L (r + 1) t} +
      ENNReal.ofReal (L * v ^ 2) * M1 ν L := by
    refine (ENNReal.add_le_add_iff_right hIfin).1 (h3.trans ?_)
    rw [add_right_comm]
    exact add_le_add_left h2 _
  set μ := (M1 ν L).toReal with hμd
  have hμ0 : 0 ≤ μ := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal (M1_ne_top (ν := ν) L), ← hμd, ← ofReal_measureReal,
    ← ENNReal.ofReal_mul hv0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add measureReal_nonneg (by positivity),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg measureReal_nonneg (by positivity))] at h4
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h5 : (1 + 2 * η) * (L * v) ≤ η :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvκ hL0) (by linarith)).trans hκL
  have h6 : 0 ≤ 1 - L * v := by nlinarith [mul_nonneg hL0 hv0]
  have h7 : (1 + 2 * η) * (1 - L * v) ≤ μ * (1 - L * v) := mul_le_mul_of_nonneg_right hμ h6
  have h8 : (1 + η) * v ≤ μ * (1 - L * v) * v := mul_le_mul_of_nonneg_right (by linarith) hv0
  nlinarith

private lemma LPr_ge {G : Tr → Prop} (hG : MeasurableSet {t | G t}) {L : ℕ} {η κ g : ℝ}
    (hη : 0 < η) (hκ : 0 < κ) (hμ : 1 + 2 * η ≤ (M1 ν L).toReal)
    (hκL : (1 + 2 * η) * (L * κ) ≤ η) (hg0 : 0 ≤ g) (hg : g ≤ (treeLaw ν).real {t | G t}) (r : ℕ) :
    min ((1 + η) ^ r * g) κ ≤ (treeLaw ν).real {t | LPr G L r t} := by
  induction r with
  | zero => exact (min_le_left _ _).trans (by simpa [LPr] using hg)
  | succ r ih =>
    refine le_trans ?_ (LPr_step hG hη hμ hκL (by positivity) (min_le_right _ _) ih)
    rw [mul_min_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ 1 + η)]
    refine min_le_min (le_of_eq (by rw [pow_succ]; ring)) ?_
    nlinarith

/-- One more generation of stars. -/
private lemma Good_step {K0 K L r m : ℕ} {u : ℝ} (hK0 : 0 < K0) (hK : ν (Set.Ioi K) ≤ 8⁻¹)
    (hu : u ≤ (treeLaw ν).real {t | LPr (Good K0 K L r m) L r t}) (hu14 : 14 ≤ K0 * u) :
    ν (Set.Icc K0 K) ≤ 2 * treeLaw ν {t | Good K0 K L r (m + 1) t} := by
  classical
  set I : Set ℕ := Set.Icc K0 K with hI
  set S : Set Tr := {t | LPr (Good K0 K L r m) L r t} with hS
  have hSm : MeasurableSet S := measurableSet_LPr (measurableSet_Good K0 K L r m) L r
  have hGm := measurableSet_Good K0 K L r (m + 1)
  set f1 : Tr → ℝ≥0∞ := fun t => if K < t [] then 1 else 0 with hf1
  have hf1m : Measurable f1 :=
    (measurable_nat' fun k => if K < k then (1 : ℝ≥0∞) else 0).comp measurable_root
  have hf1i : ∫⁻ t, f1 t ∂(treeLaw ν) = ν (Set.Ioi K) := by
    rw [hf1, lintegral_root fun k => if K < k then 1 else 0, lintegral_ite_one]; rfl
  set f2 : Tr → ℝ≥0∞ := fun t => ENNReal.ofReal (1 - 1 / 2 * S.indicator 1 t) with hf2
  have hf2m : Measurable f2 :=
    (measurable_const.sub ((measurable_one.indicator hSm).const_mul _)).ennreal_ofReal
  set w := (treeLaw ν).real S with hw
  have hf2i : ∫⁻ t, f2 t ∂(treeLaw ν) ≤ ENNReal.ofReal (1 - w / 2) := by
    have h1 : ∀ t, f2 t = 2⁻¹ + 2⁻¹ * Sᶜ.indicator 1 t := by
      intro t
      by_cases ht : t ∈ S
      · have : t ∉ Sᶜ := fun h => h ht
        simp only [hf2, Set.indicator_of_mem ht, Set.indicator_of_notMem this, Pi.one_apply,
          mul_one,
          mul_zero, add_zero]
        rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos]
        simp
      · have : t ∈ Sᶜ := ht
        simp only [hf2, Set.indicator_of_notMem ht, Set.indicator_of_mem this, Pi.one_apply,
          mul_one,
          mul_zero, sub_zero, ENNReal.ofReal_one]
        exact (ENNReal.inv_two_add_inv_two).symm
    rw [lintegral_congr h1, lintegral_add_left measurable_const,
      lintegral_const_mul _ (measurable_one.indicator hSm.compl), lintegral_indicator_one hSm.compl,
      ← ofReal_measureReal, probReal_compl_eq_one_sub hSm, ← hw]
    have hw1 : w ≤ 1 := measureReal_le_one
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
    simp only [lintegral_const, measure_univ, mul_one]
    rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num)
      (mul_nonneg (by norm_num) (by linarith))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set a1 : ℕ → ℝ≥0∞ := I.indicator fun k => 2 * (k : ℝ≥0∞)⁻¹ with ha1
  set a2 : ℕ → ℝ≥0∞ := I.indicator fun _ => 256 with ha2
  have hpt : ∀ t : Tr, I.indicator 1 (t []) ≤ {t | Good K0 K L r (m + 1) t}.indicator 1 t +
      (a1 (t []) * ∑ i ∈ Finset.range (t []), f1 (sub i t) +
        a2 (t []) * ∏ i ∈ Finset.range (t []), f2 (sub i t)) := by
    intro t
    by_cases ht : t [] ∈ I
    swap
    · rw [Set.indicator_of_notMem ht]; exact bot_le
    have htp : 0 < t [] := hK0.trans_le ht.1
    rw [Set.indicator_of_mem ht, Pi.one_apply]
    by_cases h1 : K0 ≤ 2 * (chL K t).card
    · set J := (Finset.range (t [])).filter fun i => sub i t ∈ S with hJ
      by_cases h2 : 8 ≤ J.card
      · obtain ⟨J', hJ', hJ8⟩ := Finset.exists_subset_card_eq h2
        rw [Set.indicator_of_mem (show t ∈ {t | Good K0 K L r (m + 1) t} from ⟨ht, h1, J',
          hJ'.trans (Finset.filter_subset _ _), hJ8, fun j hj => (Finset.mem_filter.1 (hJ' hj)).2⟩)]
        exact le_self_add
      · refine le_add_left (le_add_left ?_)
        rw [ha2, Set.indicator_of_mem ht]
        have h3 : ∏ i ∈ Finset.range (t []), f2 (sub i t) = 2⁻¹ ^ J.card := by
          have : ∀ i ∈ Finset.range (t []), f2 (sub i t) = if sub i t ∈ S then 2⁻¹ else 1 := by
            intro i _
            by_cases hi : sub i t ∈ S
            · simp only [hf2, Set.indicator_of_mem hi, Pi.one_apply, mul_one, ite_eq_left hi]
              rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos]
              simp
            · simp [hf2, Set.indicator_of_notMem hi, ite_eq_right hi]
          rw [Finset.prod_congr rfl this, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
            mul_one]
        rw [h3]
        calc (1 : ℝ≥0∞) = 256 * 2⁻¹ ^ 8 := by
              rw [← ENNReal.inv_pow, show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num]
              exact (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
          _ ≤ _ := mul_le_mul_right (pow_le_pow_right_of_le_one' (by simp) (by omega)) _
    · refine le_add_left (le_add_right ?_)
      rw [ha1, Set.indicator_of_mem ht]
      have h3 : ∑ i ∈ Finset.range (t []), f1 (sub i t) =
          (((Finset.range (t [])).filter fun i => K < t [i]).card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e : sub i t [] = t [i] := rfl
        simp only [hf1, e]; split_ifs <;> simp
      have h4 : (chL K t).card + ((Finset.range (t [])).filter fun i => K < t [i]).card = t [] := by
        have h5 : chL K t = (Finset.range (t [])).filter fun i => t [i] ≤ K := by
          simp [chL, show t [] ≤ K from ht.2]
        have h6 := Finset.card_filter_add_card_filter_not (s := Finset.range (t []))
          (fun i => t [i] ≤ K)
        simp only [not_le, Finset.card_range] at h6
        rw [h5]; exact h6
      have h5 : t [] ≤ 2 * ((Finset.range (t [])).filter fun i => K < t [i]).card := by
        have := ht.1; omega
      rw [h3]
      calc (1 : ℝ≥0∞) = ((t [] : ℕ) : ℝ≥0∞)⁻¹ * (t [] : ℕ) :=
            (ENNReal.inv_mul_cancel (by simpa using htp.ne') (by simp)).symm
        _ ≤ ((t [] : ℕ) : ℝ≥0∞)⁻¹ *
            ((2 * ((Finset.range (t [])).filter fun i => K < t [i]).card : ℕ) : ℝ≥0∞) := by
            gcongr
        _ = _ := by push_cast; ring
  have hm1 : Measurable fun t : Tr => a1 (t []) * ∑ i ∈ Finset.range (t []), f1 (sub i t) := by
    have h1 : Measurable fun q : ℕ × (ℕ → Tr) => a1 q.1 * ∑ i ∈ Finset.range q.1, f1 (q.2 i) :=
      measurable_from_prod_countable_right fun k => by
        have h2 : Measurable fun g : ℕ → Tr => ∑ i ∈ Finset.range k, f1 (g i) :=
          Finset.measurable_sum _ fun i _ => hf1m.comp (measurable_pi_apply i)
        exact h2.const_mul (a1 k)
    exact h1.comp (measurable_root.prodMk (Measurable.of_eval fun i => measurable_sub i))
  have h := lintegral_mono (μ := treeLaw ν) hpt
  rw [lintegral_root (I.indicator 1), lintegral_indicator_one MeasurableSet.of_discrete,
    lintegral_add_left (measurable_one.indicator hGm), lintegral_indicator_one hGm,
    lintegral_add_left hm1, lintegral_tree_sum_w a1 hf1m, lintegral_tree_prod_w a2 hf2m, hf1i] at h
  have hA : (∫⁻ k, a1 k * k ∂ν) * ν (Set.Ioi K) ≤ 4⁻¹ * ν I := by
    have h1 : ∀ k : ℕ, a1 k * k ≤ 2 * I.indicator 1 k := by
      intro k
      by_cases hk : k ∈ I
      · rw [ha1, Set.indicator_of_mem hk, Set.indicator_of_mem hk, Pi.one_apply, mul_one, mul_assoc]
        exact mul_le_of_le_one_right' (ENNReal.inv_mul_le_one _)
      · rw [ha1, Set.indicator_of_notMem hk, zero_mul]; exact bot_le
    calc _ ≤ (2 * ν I) * 8⁻¹ := by
          refine mul_le_mul' ((lintegral_mono h1).trans (le_of_eq ?_)) hK
          rw [lintegral_const_mul _ (measurable_nat' _),
            lintegral_indicator_one MeasurableSet.of_discrete]
      _ = 4⁻¹ * ν I := by
          rw [mul_right_comm]
          congr 1
          rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
            ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have hB : ∫⁻ k, a2 k * (∫⁻ t, f2 t ∂(treeLaw ν)) ^ k ∂ν ≤ 4⁻¹ * ν I := by
    have h1 : ∀ k : ℕ, a2 k * (∫⁻ t, f2 t ∂(treeLaw ν)) ^ k ≤ 4⁻¹ * I.indicator 1 k := by
      intro k
      by_cases hk : k ∈ I
      · rw [ha2, Set.indicator_of_mem hk, Set.indicator_of_mem hk, Pi.one_apply, mul_one]
        have hw1 : w ≤ 1 := measureReal_le_one
        have h2 : (1 - w / 2) ^ k ≤ Real.exp (-7) := by
          have hkk : (K0 : ℝ) ≤ k := by exact_mod_cast hk.1
          have hKp : (0 : ℝ) < K0 := by exact_mod_cast hK0
          have hu0 : 0 < u := by
            by_contra h0
            have := mul_nonpos_of_nonneg_of_nonpos hKp.le (not_lt.1 h0)
            linarith
          have h7 : (14 : ℝ) ≤ k * w :=
            hu14.trans (mul_le_mul hkk hu hu0.le (Nat.cast_nonneg k))
          calc (1 - w / 2) ^ k ≤ Real.exp (-(w / 2)) ^ k :=
                pow_le_pow_left₀ (by linarith)
                  (by have := Real.add_one_le_exp (-(w / 2)); linarith) k
            _ = Real.exp (k * (-(w / 2))) := by rw [Real.exp_nat_mul]
            _ ≤ _ := Real.exp_le_exp.2 (by linarith)
        have h3 : Real.exp (-7) ≤ 1 / 1024 := by
          rw [Real.exp_neg, inv_eq_one_div]
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
          calc (1024 : ℝ) ≤ 2.7 ^ 7 := by norm_num
            _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h4 7
            _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
        calc 256 * (∫⁻ t, f2 t ∂(treeLaw ν)) ^ k ≤
              ENNReal.ofReal 256 * ENNReal.ofReal (1 / 1024) := by
              refine mul_le_mul' (by simp) ((pow_le_pow_left' hf2i k).trans ?_)
              rw [← ENNReal.ofReal_pow (by linarith)]
              exact ENNReal.ofReal_le_ofReal (h2.trans h3)
          _ = 4⁻¹ := by
              rw [← ENNReal.ofReal_mul (by norm_num), show (256 * (1 / 1024) : ℝ) = 4⁻¹ by norm_num,
                ENNReal.ofReal_inv_of_pos (by norm_num)]
              simp
      · rw [ha2, Set.indicator_of_notMem hk, zero_mul]; exact bot_le
    refine (lintegral_mono h1).trans (le_of_eq ?_)
    rw [lintegral_const_mul _ (measurable_nat' _),
      lintegral_indicator_one MeasurableSet.of_discrete]
  have hfin := h.trans (add_le_add_right (add_le_add hA hB) _)
  have hq : 4⁻¹ * ν I + 4⁻¹ * ν I = 2⁻¹ * ν I := by
    rw [← add_mul]; congr 1
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]
  rw [hq] at hfin
  have hhalf : ν I = 2⁻¹ * ν I + 2⁻¹ * ν I := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hne : 2⁻¹ * ν I ≠ ⊤ := ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have h9 : 2⁻¹ * ν I ≤ treeLaw ν {t | Good K0 K L r (m + 1) t} := by
    refine (ENNReal.add_le_add_iff_right hne).1 ?_
    rw [← hhalf]; exact hfin
  calc ν I = 2 * (2⁻¹ * ν I) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ _ := mul_le_mul_right h9 _

/-- **Expected lower bound with stars.** -/
private lemma le_hitP_int_B {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) {K0 K L r : ℕ}
    (hL : L ≤ K) (hK0 : 24 ≤ lam ^ 2 * K0)
    (hε : 96 * Real.exp (-(lam ^ 2 * K0 / 72)) ≤ lam * (lam / 8) ^ r) {η κ : ℝ}
    (hη : 0 < η) (hκ : 0 < κ) (hμ : 1 + 2 * η ≤ (M1 ν L).toReal)
    (hκL : (1 + 2 * η) * (L * κ) ≤ η) (hK : ν (Set.Ioi K) ≤ 8⁻¹)
    (h14 : 14 ≤ K0 * min ((1 + η) ^ r * (ν.real (Set.Icc K0 K) / 2)) κ) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (ν.real (Set.Icc K0 K) / 8) ≤ ∫⁻ t, hitP (chL K) lam n t ∂(treeLaw ν) := by
  have hK0' : 0 < K0 := by
    rcases Nat.eq_zero_or_pos K0 with h | h
    · subst h; norm_num at hK0
    · exact h
  have hg : ∀ m, ν.real (Set.Icc K0 K) / 2 ≤ (treeLaw ν).real {t | Good K0 K L r m t} := by
    intro m
    induction m with
    | zero =>
      have h1 : treeLaw ν {t | Good K0 K L r 0 t} = ν (Set.Icc K0 K) := by
        have h2 := lintegral_root (ν := ν) ((Set.Icc K0 K).indicator 1)
        rw [lintegral_indicator_one MeasurableSet.of_discrete] at h2
        rw [← h2, ← lintegral_indicator_one (measurableSet_Good K0 K L r 0)]
        rfl
      have h3 : (treeLaw ν).real {t | Good K0 K L r 0 t} = ν.real (Set.Icc K0 K) := by
        rw [Measure.real, Measure.real, h1]
      rw [h3]
      have : 0 ≤ ν.real (Set.Icc K0 K) := measureReal_nonneg
      linarith
    | succ m ih =>
      have h1 := Good_step (ν := ν) hK0' hK (LPr_ge (measurableSet_Good K0 K L r m) hη hκ hμ hκL
        (by have : 0 ≤ ν.real (Set.Icc K0 K) := measureReal_nonneg
            linarith) ih r) h14
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) h1
      rw [ENNReal.toReal_mul] at h2
      simp only [ENNReal.toReal_ofNat] at h2
      change ν.real _ ≤ 2 * (treeLaw ν).real _ at h2
      linarith
  have h1 : ∀ t, ENNReal.ofReal (1 / 4) * {t | Good K0 K L r n t}.indicator 1 t ≤
      hitP (chL K) lam n t := by
    intro t
    by_cases ht : Good K0 K L r n t
    · rw [Set.indicator_of_mem (show t ∈ {t | Good K0 K L r n t} from ht), Pi.one_apply, mul_one]
      exact le_hitP_of_Good hlam hlam1 hL hK0 hε hn ht
    · rw [Set.indicator_of_notMem (show t ∉ {t | Good K0 K L r n t} from ht), mul_zero]
      exact bot_le
  refine le_trans ?_ (lintegral_mono h1)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator_one (measurableSet_Good K0 K L r n), ← ofReal_measureReal,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by have := hg n; linarith)

end GoodInt

/-! ### A covering bound for the survival probability -/

section Cover

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ν : Measure ℕ} {ξ : List ℕ → Ω → ℕ}
  {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ}

private lemma measure_hitEv_inter {ch : Tr → Finset ℕ} (hch : ∀ i, MeasurableSet {t | i ∈ ch t})
    (lam : ℝ) (n : ℕ) {G : Set Tr} (hG : MeasurableSet G) :
    ((treeLaw ν).prod clkLaw) (hitEv ch lam n ∩ Prod.fst ⁻¹' G) =
      ∫⁻ t, G.indicator (hitP ch lam n) t ∂(treeLaw ν) := by
  rw [Measure.prod_apply ((measurableSet_hitEv hch lam n).inter (measurable_fst hG))]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ G
  · rw [Set.indicator_of_mem ht]
    have : Prod.mk t ⁻¹' (hitEv ch lam n ∩ Prod.fst ⁻¹' G) =
        {X : Clk → ℕ → ℝ | (fun j : clocks ch n t => X j.1) ∈ hitSet lam (clocks ch n t) n} := by
      ext X
      simp only [hitEv, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, ht, and_true]
    rw [this, clkLaw_restr _ (measurableSet_hitSet _ _ _)]; rfl
  · rw [Set.indicator_of_notMem ht]
    have : Prod.mk t ⁻¹' (hitEv ch lam n ∩ Prod.fst ⁻¹' G) = ∅ := by
      ext X
      simp only [Set.mem_preimage, Set.mem_inter_iff, ht, and_false, Set.mem_empty_iff_false]
    rw [this, measure_empty]

/-- The survival probability is bounded by reaching different depths on different trees. -/
private lemma surv_le_cover (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {lam : ℝ} (hlam : 0 < lam) (T : ℕ) (imm : Bool)
    {ι : Type*} (I : Finset ι) {n : ι → ℕ} (hn : ∀ i ∈ I, 0 < n i) {G : ι → Set Tr}
    (hG : ∀ i, MeasurableSet (G i)) {B : Set Tr} (hB : MeasurableSet B)
    (hc : ∀ t, t ∈ B ∨ ∃ i ∈ I, t ∈ G i) :
    P {ω | {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite} ≤
      treeLaw ν B + ∑ i ∈ I, ∫⁻ t, (G i).indicator (hitP (chU T) lam (n i)) t ∂(treeLaw ν) := by
  have hm : ∀ i, MeasurableSet (hitEv (chU T) lam (n i) ∩ Prod.fst ⁻¹' G i) := fun i =>
    (measurableSet_hitEv (measurableSet_chU T) lam (n i)).inter (measurable_fst (hG i))
  have hBm : MeasurableSet (Prod.fst ⁻¹' B : Set (Tr × (Clk → ℕ → ℝ))) := measurable_fst hB
  have hUm : MeasurableSet ((Prod.fst ⁻¹' B : Set (Tr × (Clk → ℕ → ℝ))) ∪
      ⋃ i ∈ I, hitEv (chU T) lam (n i) ∩ Prod.fst ⁻¹' G i) :=
    hBm.union (Finset.measurableSet_biUnion _ fun i _ => hm i)
  have h1 : ∀ᵐ z ∂((treeLaw ν).prod clkLaw), z.2 ∈ goodClk :=
    Measure.quasiMeasurePreserving_snd.ae ae_goodClk
  have h2 : ∀ᵐ z ∂((treeLaw ν).prod clkLaw), ∀ i ∈ I, ∀ F : Finset Clk,
      (.inr [] : Clk) ∈ F → ∀ N, (fun j : F => z.2 j.1) ∈ Chained (fun j : F => rate lam j.1)
        {v | n i ≤ v.length} N ({[]}, {[]}) → (fun j : F => z.2 j.1) ∈ hitSet lam F (n i) :=
    (ae_ball_iff I.countable_toSet).2 fun i _ =>
      Measure.quasiMeasurePreserving_snd.ae (ae_chained hlam (n i))
  rw [← hZ.map_eq] at h1 h2
  have h3 : P {ω | {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite} ≤
      ((treeLaw ν).prod clkLaw) ((Prod.fst ⁻¹' B : Set (Tr × (Clk → ℕ → ℝ))) ∪
        ⋃ i ∈ I, hitEv (chU T) lam (n i) ∩ Prod.fst ⁻¹' G i) := by
    rw [← hZ.map_eq, Measure.map_apply_of_aemeasurable hZ.aemeasurable hUm]
    refine measure_mono_ae ?_
    filter_upwards [ae_of_ae_map hZ.aemeasurable h1, ae_of_ae_map hZ.aemeasurable h2]
      with ω hω1 hω2 hω
    have hω' : {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite := hω
    rcases hc (fun v => ξ v ω) with hb | ⟨i, hi, hgi⟩
    · exact Or.inl hb
    refine Or.inr (Set.mem_iUnion₂.2 ⟨i, hi, ?_, hgi⟩)
    obtain ⟨v, hv, hvn⟩ : ∃ v, everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω ∧
        n i ≤ v.length := by
      by_contra hcon
      push Not at hcon
      refine hω' (((clocks (chU T) (n i) fun v => ξ v ω).toRight).finite_toSet.subset
        fun v hv => ?_)
      refine Finset.mem_coe.2 (Finset.mem_toRight.2 (inr_mem_clocks.2 ⟨(hcon v hv).le, ?_⟩))
      obtain ⟨hops, hne, -, h4, h5⟩ := hv
      have := chain_last_mem hops hne 0 h5
      rw [h4] at this
      exact IsV_of_inTree this
    obtain ⟨N, hN⟩ := chained_of_everInfected (t := fun v => ξ v ω) hlam
      (fun v hv => IsV_of_inTree hv) (hn i hi) hω1 hvn hv
    exact hω2 i hi _ (root_mem_clocks _ _ _) N hN
  refine h3.trans ((measure_union_le _ _).trans (add_le_add (le_of_eq ?_)
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (measure_hitEv_inter (measurableSet_chU T) lam (n i) (hG i)).le))))
  rw [← Measure.fst_apply hB, Measure.fst_prod]

private lemma hitP_le_one (ch : Tr → Finset ℕ) (lam : ℝ) (n : ℕ) (t : Tr) :
    hitP ch lam n t ≤ 1 := prob_le_one

end Cover

/-! ### Asymptotics as the infection rate tends to zero -/

section Asym

private lemma ev_log_ge (M : ℝ) : ∀ᶠ lam in 𝓝[>] (0 : ℝ), M ≤ Real.log (1 / lam) := by
  have h1 : Tendsto (fun lam : ℝ => 1 / lam) (𝓝[>] 0) atTop := by
    simpa using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  exact (Real.tendsto_log_atTop.comp h1).eventually_ge_atTop M

private lemma ev_pos : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam := eventually_mem_nhdsWithin

private lemma ev_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ≤ ε :=
  eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hε)

/-- Powers of the rate beat powers of its logarithm. -/
private lemma ev_rpow_log {a : ℝ} (ha : 0 < a) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ^ a * Real.log (1 / lam) ^ b ≤ ε := by
  have h1 : Tendsto (fun lam : ℝ => 1 / lam) (𝓝[>] 0) atTop := by
    simpa using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  have h2 := h1.eventually ((isLittleO_log_rpow_rpow_atTop b ha).bound hε)
  filter_upwards [h2, ev_pos, ev_log_ge 0] with lam h3 h4 h5
  have h6 : 0 < lam ^ a := Real.rpow_pos_of_pos h4 a
  have h7 : (1 / lam) ^ a = (lam ^ a)⁻¹ := by rw [one_div, Real.inv_rpow h4.le]
  rw [h7, Real.norm_of_nonneg (Real.rpow_nonneg h5 b),
    Real.norm_of_nonneg (inv_nonneg.2 h6.le)] at h3
  calc lam ^ a * Real.log (1 / lam) ^ b ≤ lam ^ a * (ε * (lam ^ a)⁻¹) :=
        mul_le_mul_of_nonneg_left h3 h6.le
    _ = ε := by field_simp

private lemma ev_rpow {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ^ a ≤ ε := by
  simpa using ev_rpow_log ha 0 hε

private lemma ev_rpow_ge {a : ℝ} (ha : 0 < a) (M : ℝ) : ∀ᶠ lam in 𝓝[>] (0 : ℝ), M ≤ lam ^ (-a) := by
  filter_upwards [ev_rpow ha (inv_pos.2 (lt_max_of_lt_right zero_lt_one : 0 < max M 1)), ev_pos]
    with lam h1 h2
  rw [Real.rpow_neg h2.le]
  exact (le_max_left _ _).trans ((le_inv_comm₀ (Real.rpow_pos_of_pos h2 a)
    (lt_max_of_lt_right zero_lt_one)).1 h1)

private lemma exp_mul_log {lam : ℝ} (h : 0 < lam) (a : ℝ) :
    Real.exp (a * Real.log (1 / lam)) = lam ^ (-a) := by
  rw [Real.rpow_def_of_pos h, one_div, Real.log_inv]; congr 1; ring

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

private lemma Ioi_le {α c2 : ℝ} (hα : 0 < α) (hc2 : 0 < c2)
    (h : ∀ k : ℕ, 1 ≤ k → ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) {K : ℕ} {x : ℝ} (hx : 0 < x)
    (hxK : x ≤ K + 1) : ν (Set.Ioi K) ≤ ENNReal.ofReal (c2 * x ^ (-α)) := by
  have h1 : Set.Ioi K = Set.Ici (K + 1) := by ext k; exact Nat.lt_iff_add_one_le
  rw [h1, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((h (K + 1) (by omega)).trans ?_)
  push_cast
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxK (by linarith)) hc2.le

private lemma M1_le {α c2 a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (haα : a ≤ α) (hc2 : 0 < c2)
    (h : ∀ k : ℕ, 1 ≤ k → ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) {K : ℕ} {x : ℝ}
    (hxK : (K : ℝ) ≤ x) : M1 ν K ≤ ENNReal.ofReal (c2 / (1 - a) * x ^ (1 - a)) := by
  refine (M1_le_sum K).trans (ENNReal.ofReal_le_ofReal ?_)
  calc _ ≤ ∑ j ∈ Finset.range K, c2 * ((j : ℝ) + 1) ^ (-a) := by
        refine Finset.sum_le_sum fun j _ => (h (j + 1) (by omega)).trans ?_
        push_cast
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
          (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
              linarith) (by linarith)) hc2.le
    _ = c2 * ∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ (-a) := by rw [Finset.mul_sum]
    _ ≤ c2 * ((K : ℝ) ^ (1 - a) / (1 - a)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_le ha0 ha1 K) hc2.le
    _ = c2 / (1 - a) * (K : ℝ) ^ (1 - a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg K) hxK (by linarith))
        (div_nonneg hc2.le (by linarith))

private lemma M2_le_rpow {α c2 : ℝ} (hα1 : α < 1) (hc2 : 0 < c2)
    (h : ∀ k : ℕ, 1 ≤ k → ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) {K : ℕ} {x : ℝ} (hx : 0 < x)
    (hxK : (K : ℝ) ≤ x) : (M2 ν K).toReal ≤ 2 * c2 * x ^ (2 - α) := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((M2_le K).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have h2 : x ^ (2 - α) = x * x ^ (1 - α) := by
    rw [show 2 - α = 1 + (1 - α) by ring, Real.rpow_add hx, Real.rpow_one]
  calc _ ≤ ∑ j ∈ Finset.range K, 2 * c2 * x ^ (1 - α) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hjx : (j : ℝ) + 1 ≤ x := by
          have : j + 1 ≤ K := Finset.mem_range.1 hj
          exact le_trans (by exact_mod_cast this) hxK
        have h3 := h (j + 1) (by omega)
        push_cast at h3
        have h4 : ((j : ℝ) + 1) ^ (1 - α) = ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (-α) := by
          rw [sub_eq_add_neg, Real.rpow_add hj1, Real.rpow_one]
        calc 2 * ((j : ℝ) + 1) * ν.real (Set.Ici (j + 1)) ≤
              2 * ((j : ℝ) + 1) * (c2 * ((j : ℝ) + 1) ^ (-α)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 2 * c2 * ((j : ℝ) + 1) ^ (1 - α) := by rw [h4]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hj1.le hjx (by linarith))
              (by positivity)
    _ = K * (2 * c2 * x ^ (1 - α)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ x * (2 * c2 * x ^ (1 - α)) := mul_le_mul_of_nonneg_right hxK (by positivity)
    _ = _ := by rw [h2]; ring

/-- A bound with a vanishing error. -/
private lemma le_of_forall_pow {s A C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ n : ℕ, s ≤ A + C * 2⁻¹ ^ n) : s ≤ A := by
  have h1 : Tendsto (fun n : ℕ => A + C * (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 (A + C * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)) (Or.inr hC))
  rw [mul_zero, add_zero] at h1
  exact ge_of_tendsto' h1 h

end Asym

/-! ### Tails with exponent at most one half -/

private lemma rpow_mul_rpow {x : ℝ} (hx : 0 < x) {a b c : ℝ} (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← h, Real.rpow_add hx]

section RegimeA

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ν : Measure ℕ} [IsProbabilityMeasure ν] {ξ : List ℕ → Ω → ℕ}
  {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ}

private lemma survProb_le {T : ℕ} {imm : Bool} {lam x : ℝ} (hx : 0 ≤ x)
    (h : P {ω | {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite} ≤
      ENNReal.ofReal x) : survProb P ξ arrT recT T imm lam ≤ x :=
  ENNReal.toReal_le_of_le_ofReal hx h

private lemma le_survProb [IsProbabilityMeasure P] {T : ℕ} {imm : Bool} {lam x : ℝ}
    (h : ENNReal.ofReal x ≤
      P {ω | {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite}) :
    x ≤ survProb P ξ arrT recT T imm lam :=
  (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h

private lemma surv_zero (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {lam : ℝ} (hlam : 0 < lam) {T : ℕ} (imm : Bool) {c : ℝ}
    (hc : 0 < c) (h1 : lam ≤ c * (1 - c * lam * T)) (h2 : ENNReal.ofReal c * M1 ν T < 1) :
    survProb P ξ arrT recT T imm lam = 0 := by
  refine le_antisymm (survProb_le le_rfl ?_) ENNReal.toReal_nonneg
  have h3 := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h2).comp (tendsto_add_atTop_nat 1)
  rw [ENNReal.ofReal_zero]
  refine ge_of_tendsto' h3 fun n => ?_
  refine (surv_le hZ hlam T imm (Nat.succ_pos n)).trans ?_
  exact (lintegral_mono fun t => hitP_le_VI hlam hc h1 (n + 1) t).trans (VI_int_le_pow hc.le _)

/-- Extinction below the critical constant. -/
private lemma regime_ext (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {α c : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (hc : 0 < c)
    (htail : Tendsto (fun k : ℕ => ν.real (Set.Ici k) / (c * (k : ℝ) ^ (-α))) atTop (𝓝 1))
    {ρ : ℝ} (hρ : ρ < ((1 - α) / (α * c)) ^ (1 / (1 - α))) {T : ℝ → ℕ}
    (hT : Tendsto T (𝓝[>] (0 : ℝ)) atTop) (imm : Bool) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), (T lam : ℝ) ≤ ρ * lam ^ (-(1 / (1 - α))) →
      survProb P ξ arrT recT (T lam) imm lam = 0 := by
  have hβ : 0 < 1 - α := by linarith
  have hT1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 1 ≤ T lam := hT.eventually_ge_atTop 1
  rcases le_or_gt ρ 0 with hρ0 | hρ0
  · filter_upwards [hT1, ev_pos] with lam h1 h2 h3
    have h4 : ρ * lam ^ (-(1 / (1 - α))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hρ0 (Real.rpow_nonneg h2.le _)
    have h5 : (1 : ℝ) ≤ T lam := by exact_mod_cast h1
    linarith
  set A : ℝ := c * α / (1 - α) with hA
  have hA0 : 0 < A := by positivity
  set y : ℝ := A * ρ ^ (1 - α) with hy
  have hρβ : 0 < ρ ^ (1 - α) := Real.rpow_pos_of_pos hρ0 _
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by
    have h1 := Real.rpow_lt_rpow hρ0.le hρ hβ
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one] at h1
    calc y < A * ((1 - α) / (α * c)) := mul_lt_mul_of_pos_left h1 hA0
      _ = 1 := by rw [hA]; field_simp
  set s : ℝ := 1 + (1 - y) / 4 with hs
  have hs1 : 1 < s := by rw [hs]; linarith
  have hsy : s ^ 2 * y < 1 := by rw [hs]; nlinarith [mul_pos hy0 (sub_pos.2 hy1)]
  have hM : ∀ᶠ lam in 𝓝[>] (0 : ℝ), (M1 ν (T lam)).toReal / (T lam : ℝ) ^ (1 - α) ≤ s * A :=
    ((M1_tendsto hα (by linarith) hc htail).comp hT).eventually_le_const (by nlinarith)
  have hγ : 1 / (1 - α) < 2 := by rw [div_lt_iff₀ hβ]; linarith
  have hsm := ev_rpow (sub_pos.2 hγ) (show 0 < (s - 1) / (s ^ 2 * ρ) by
    have := sub_pos.2 hs1; positivity)
  filter_upwards [hT1, ev_pos, hM, hsm] with lam h1 h2 h3 h4 h5
  have hTp : (0 : ℝ) < T lam := by exact_mod_cast h1
  have hTb := Real.rpow_pos_of_pos hTp (1 - α)
  rw [div_le_iff₀ hTb] at h3
  refine surv_zero hZ h2 imm (c := s * lam) (by positivity) ?_ ?_
  · have h6 : lam ^ 2 * (T lam : ℝ) ≤ ρ * lam ^ (2 - 1 / (1 - α)) := by
      calc lam ^ 2 * (T lam : ℝ) ≤ lam ^ 2 * (ρ * lam ^ (-(1 / (1 - α)))) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = ρ * (lam ^ (2 : ℝ) * lam ^ (-(1 / (1 - α)))) := by rw [Real.rpow_two]; ring
        _ = _ := by
            rw [rpow_mul_rpow h2 (show 2 + -(1 / (1 - α)) = 2 - 1 / (1 - α) by ring)]
    rw [le_div_iff₀ (by positivity)] at h4
    have h7 : s ^ 2 * (lam ^ 2 * (T lam : ℝ)) ≤ s - 1 :=
      (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (by linarith)
    have h8 : s * (s * lam * lam * (T lam : ℝ)) ≤ s - 1 := by linarith
    nlinarith
  · have h6 : (T lam : ℝ) ^ (1 - α) ≤ ρ ^ (1 - α) * lam ^ (-1 : ℝ) := by
      refine (Real.rpow_le_rpow hTp.le h5 hβ.le).trans (le_of_eq ?_)
      rw [Real.mul_rpow hρ0.le (Real.rpow_nonneg h2.le _), ← Real.rpow_mul h2.le]
      congr 2; field_simp
    rw [← ENNReal.ofReal_toReal (M1_ne_top (ν := ν) (T lam)), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    calc s * lam * (M1 ν (T lam)).toReal ≤ s * lam * (s * A * (ρ ^ (1 - α) * lam ^ (-1 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h6 (by positivity)))
            (by positivity)
      _ = s ^ 2 * y := by rw [Real.rpow_neg_one, hy]; field_simp
      _ < 1 := hsy

/-- Extinction for small thresholds when the tail exponent is one half. -/
private lemma regime_ext_half (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {c2 : ℝ} (hc2 : 0 < c2)
    (h : ∀ k : ℕ, 1 ≤ k → ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ lam : ℝ, 0 < lam → ∀ (T : ℕ) (imm : Bool), (T : ℝ) ≤ ρ * lam ^ (-2 : ℝ) →
      survProb P ξ arrT recT T imm lam = 0 := by
  refine ⟨min (1 / 4) ((1 / (8 * c2)) ^ 2), lt_min (by norm_num) (by positivity),
    fun lam hl T imm hT => ?_⟩
  set ρ := min (1 / 4 : ℝ) ((1 / (8 * c2)) ^ 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hl2 : lam ^ (-2 : ℝ) = (lam ^ 2)⁻¹ := by rw [Real.rpow_neg hl.le, Real.rpow_two]
  refine surv_zero hZ hl imm (c := 2 * lam) (by positivity) ?_ ?_
  · have h1 : lam ^ 2 * (T : ℝ) ≤ 1 / 4 := by
      calc lam ^ 2 * (T : ℝ) ≤ lam ^ 2 * (ρ * lam ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hT (by positivity)
        _ = ρ := by rw [hl2]; field_simp
        _ ≤ 1 / 4 := min_le_left _ _
    nlinarith
  · have h1 := M1_le (ν := ν) (a := 1 / 2) (by norm_num) (by norm_num) le_rfl hc2 h hT
    have h2 : (ρ * lam ^ (-2 : ℝ)) ^ (1 - 1 / 2 : ℝ) ≤ 1 / (8 * c2) * lam⁻¹ := by
      have h3 : ρ * lam ^ (-2 : ℝ) ≤ (1 / (8 * c2) * lam⁻¹) ^ 2 := by
        rw [hl2, mul_pow, inv_pow]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      refine (Real.rpow_le_rpow (by positivity) h3 (by norm_num)).trans (le_of_eq ?_)
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
      norm_num
    calc ENNReal.ofReal (2 * lam) * M1 ν T ≤ ENNReal.ofReal (2 * lam) *
          ENNReal.ofReal (c2 / (1 - 1 / 2) * (1 / (8 * c2) * lam⁻¹)) := by
          refine mul_le_mul_right (h1.trans (ENNReal.ofReal_le_ofReal ?_)) _
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; norm_num
      _ < 1 := by rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]; norm_num

/-- The upper bound for tail exponents at most one half. -/
private lemma regime_upA (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {α c2 : ℝ} (hα : 0 < α) (hα2 : α ≤ 1 / 2) (hc2 : 0 < c2)
    (h : ∀ k : ℕ, 1 ≤ k → ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) :
    ∃ b : ℝ, 0 < b ∧ ∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∀ (T : ℕ) (imm : Bool),
      survProb P ξ arrT recT T imm lam ≤ b * lam ^ (α / (1 - α)) := by
  have hβ : 0 < 1 - α := by linarith
  set γ : ℝ := 1 / (1 - α) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ2 : γ ≤ 2 := by rw [hγ, div_le_iff₀ hβ]; linarith
  have hγβ : γ * (1 - α) = 1 := by rw [hγ]; field_simp
  set C : ℝ := c2 / (1 - α) with hC
  have hC0 : 0 < C := by positivity
  set ε : ℝ := min (1 / 4) ((1 / (4 * C)) ^ γ) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  refine ⟨2 * (c2 * ε ^ (-α)), by positivity, fun lam hl hl1 T imm => ?_⟩
  have hx0 : 0 < ε * lam ^ (-γ) := by positivity
  set K : ℕ := ⌊ε * lam ^ (-γ)⌋₊ with hK
  have hK1 : (K : ℝ) ≤ ε * lam ^ (-γ) := Nat.floor_le hx0.le
  have hK2 : ε * lam ^ (-γ) ≤ K + 1 := (Nat.lt_floor_add_one _).le
  have h1 : lam ≤ 2 * lam * (1 - 2 * lam * lam * K) := by
    have h2 : lam ^ 2 * (K : ℝ) ≤ 1 / 4 := by
      calc lam ^ 2 * (K : ℝ) ≤ lam ^ 2 * (ε * lam ^ (-γ)) :=
            mul_le_mul_of_nonneg_left hK1 (by positivity)
        _ = ε * (lam ^ (2 : ℝ) * lam ^ (-γ)) := by rw [Real.rpow_two]; ring
        _ = ε * lam ^ (2 - γ) := by rw [rpow_mul_rpow hl (show 2 + -γ = 2 - γ by ring)]
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one hl.le hl1 (by linarith)) hε0.le
        _ ≤ 1 / 4 := by rw [mul_one]; exact min_le_left _ _
    nlinarith
  have h3 : ENNReal.ofReal (2 * lam) * M1 ν K ≤ 2⁻¹ := by
    have h4 := M1_le (ν := ν) hα (by linarith) le_rfl hc2 h hK1
    have h5 : (ε * lam ^ (-γ)) ^ (1 - α) ≤ 1 / (4 * C) * lam⁻¹ := by
      rw [Real.mul_rpow hε0.le (Real.rpow_nonneg hl.le _), ← Real.rpow_mul hl.le,
        show -γ * (1 - α) = -1 by linarith, Real.rpow_neg_one]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (Real.rpow_le_rpow hε0.le (min_le_right _ _) hβ.le).trans (le_of_eq ?_)
      rw [← Real.rpow_mul (by positivity), hγβ, Real.rpow_one]
    calc _ ≤ ENNReal.ofReal (2 * lam) * ENNReal.ofReal (C * (1 / (4 * C) * lam⁻¹)) :=
          mul_le_mul_right (h4.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left h5 hC0.le))) _
      _ = ENNReal.ofReal 2⁻¹ := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; norm_num
      _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
  refine survProb_le (by positivity) ?_
  have h6 : P {ω | {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite} ≤
      2 * ν (Set.Ioc K T) := by
    refine le_of_forall_pow (C := 2⁻¹) (by simp) fun n => ?_
    refine (surv_le hZ hl T imm (Nat.succ_pos n)).trans ?_
    refine (lintegral_mono fun t => hitP_le_VI hl (by positivity) h1 (n + 1) t).trans ?_
    exact (VI_int_le (by positivity) h3 _).trans (le_of_eq (by rw [pow_succ']))
  refine h6.trans ?_
  calc 2 * ν (Set.Ioc K T) ≤ 2 * ENNReal.ofReal (c2 * (ε * lam ^ (-γ)) ^ (-α)) :=
        mul_le_mul_right ((measure_mono Set.Ioc_subset_Ioi_self).trans (Ioi_le hα hc2 h hx0 hK2)) _
    _ = ENNReal.ofReal (2 * (c2 * (ε * lam ^ (-γ)) ^ (-α))) := by
        rw [ENNReal.ofReal_mul zero_le_two]; simp
    _ = _ := by
        congr 1
        rw [Real.mul_rpow hε0.le (Real.rpow_nonneg hl.le _), ← Real.rpow_mul hl.le,
          show -γ * -α = α / (1 - α) by rw [hγ]; ring]
        ring

/-- The lower bound for tail exponents at most one half. -/
private lemma regime_lowA [IsProbabilityMeasure P]
    (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {α c : ℝ} (hα : 0 < α) (hα2 : α ≤ 1 / 2) (hc : 0 < c)
    (htail : Tendsto (fun k : ℕ => ν.real (Set.Ici k) / (c * (k : ℝ) ^ (-α))) atTop (𝓝 1))
    {ρ : ℝ} (hρ : ((1 - α) / (α * c)) ^ (1 / (1 - α)) < ρ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ (T : ℕ) (imm : Bool),
      ρ * lam ^ (-(1 / (1 - α))) ≤ T →
        a * lam ^ (α / (1 - α)) ≤ survProb P ξ arrT recT T imm lam := by
  obtain ⟨c1, c2, hc1, hc2, htb⟩ := tail_bounds hα hc htail
  have h : ∀ k : ℕ, 1 ≤ k → ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α) := fun k hk => (htb k hk).2
  have hβ : 0 < 1 - α := by linarith
  set γ : ℝ := 1 / (1 - α) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγβ : γ * (1 - α) = 1 := by rw [hγ]; field_simp
  have hρ0 : 0 < ρ := lt_of_le_of_lt (by positivity) hρ
  set A : ℝ := c * α / (1 - α) with hA
  have hA0 : 0 < A := by positivity
  set y : ℝ := A * ρ ^ (1 - α) with hy
  have hy1 : 1 < y := by
    have h1 := Real.rpow_lt_rpow (by positivity) hρ hβ
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one] at h1
    calc 1 = A * ((1 - α) / (α * c)) := by rw [hA]; field_simp
      _ < y := mul_lt_mul_of_pos_left h1 hA0
  -- a small loss
  obtain ⟨s, hs1, hsy⟩ : ∃ s : ℝ, 1 < s ∧ s ^ 2 * ((1 + y) / 2) ≤ y := by
    refine ⟨Real.sqrt (2 * y / (1 + y)), ?_, ?_⟩
    · rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div (by linarith)]; linarith
    · rw [Real.sq_sqrt (by positivity)]
      refine le_of_eq ?_
      field_simp
  set D : ℝ := 2 * c2 * (2 * ρ) ^ (2 - α) with hD
  have hD0 : 0 < D := by positivity
  set a : ℝ := (y - 1) / (2 * D) with ha
  have ha0 : 0 < a := by have := sub_pos.2 hy1; positivity
  refine ⟨a, ha0, ?_⟩
  have hKt : Tendsto (fun lam : ℝ => ⌈ρ * lam ^ (-γ)⌉₊) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [ev_rpow_ge hγ0 (N / ρ)] with lam h1
    rw [div_le_iff₀ hρ0] at h1
    exact (Nat.cast_le (α := ℝ)).1 ((by linarith : (N : ℝ) ≤ ρ * lam ^ (-γ)).trans (Nat.le_ceil _))
  have hM : ∀ᶠ lam in 𝓝[>] (0 : ℝ), A / s ≤ (M1 ν ⌈ρ * lam ^ (-γ)⌉₊).toReal /
      (⌈ρ * lam ^ (-γ)⌉₊ : ℝ) ^ (1 - α) :=
    ((M1_tendsto hα (by linarith) hc htail).comp hKt).eventually_const_le
      ((div_lt_iff₀ (by linarith)).2 (by nlinarith))
  have hαγ : 0 < α / (1 - α) := by positivity
  filter_upwards [ev_pos, hM, ev_rpow_ge hγ0 (1 / ρ), ev_le (show 0 < min 1 ((s - 1) / 3) from
      lt_min one_pos (by have := sub_pos.2 hs1; positivity)),
    ev_rpow hαγ (show 0 < 1 / (2 * a) by positivity),
    ev_rpow (show 0 < γ * α by positivity) (show 0 < ρ ^ α / (2 * c2) by positivity)]
    with lam hl h1 h2 h3 h4 h5 T imm hT
  set x : ℝ := ρ * lam ^ (-γ) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : 1 ≤ x := by rw [div_le_iff₀ hρ0] at h2; linarith
  set K : ℕ := ⌈x⌉₊ with hK
  have hK1 : x ≤ K := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ 2 * x := (Nat.ceil_lt_add_one hx0.le).le.trans (by linarith)
  have hKT : K ≤ T := Nat.ceil_le.2 hT
  have hKp : (0 : ℝ) < K := hx0.trans_le hK1
  have hls : (1 + lam) ^ 2 ≤ s := by
    have h6 := h3.trans (min_le_left _ _)
    have h7 := h3.trans (min_le_right _ _)
    nlinarith
  refine le_survProb (le_surv hZ hl hKT imm fun n hn => ?_)
  refine le_hitP_int_A hl (m := lam / (1 + lam)) rfl (by positivity) ?_ ?_ hn
  · -- the root has few children with probability at least one half
    have h6 : a * lam ^ (α / (1 - α)) ≤ 1 / 2 := by
      calc _ ≤ a * (1 / (2 * a)) := mul_le_mul_of_nonneg_left h4 ha0.le
        _ = _ := by field_simp
    have h7 : ν.real (Set.Ioi K) ≤ 1 / 2 := by
      refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ((Ioi_le hα hc2 h hx0
        (hK1.trans (by linarith))).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [hx, Real.mul_rpow hρ0.le (Real.rpow_nonneg hl.le _), ← Real.rpow_mul hl.le,
        show -γ * -α = γ * α by ring, Real.rpow_neg hρ0.le]
      calc c2 * ((ρ ^ α)⁻¹ * lam ^ (γ * α)) ≤ c2 * ((ρ ^ α)⁻¹ * (ρ ^ α / (2 * c2))) := by
            gcongr
        _ = 1 / 2 := by field_simp
    have h8 : ν.real (Set.Iic K) = 1 - ν.real (Set.Ioi K) := by
      have h9 := probReal_compl_eq_one_sub (μ := ν) (s := Set.Ioi K) MeasurableSet.of_discrete
      rwa [Set.compl_Ioi] at h9
    rw [← ofReal_measureReal, h8]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · set μ1 := (M1 ν K).toReal with hμ1
    set μ2 := (M2 ν K).toReal with hμ2
    have hKb : 0 < (K : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hKp _
    have h6 : y / s ≤ lam * μ1 := by
      rw [le_div_iff₀ hKb] at h1
      have h7 : ρ ^ (1 - α) * lam⁻¹ ≤ (K : ℝ) ^ (1 - α) := by
        refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow hx0.le hK1 hβ.le)
        rw [hx, Real.mul_rpow hρ0.le (Real.rpow_nonneg hl.le _), ← Real.rpow_mul hl.le,
          show -γ * (1 - α) = -1 by linarith, Real.rpow_neg_one]
      calc y / s = lam * (A / s * (ρ ^ (1 - α) * lam⁻¹)) := by rw [hy]; field_simp
        _ ≤ lam * (A / s * (K : ℝ) ^ (1 - α)) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hl.le
    have hs0 : 0 < s := by linarith
    have h7 : (1 + y) / 2 ≤ lam / (1 + lam) * μ1 * (1 - lam / (1 + lam)) := by
      have e : lam / (1 + lam) * μ1 * (1 - lam / (1 + lam)) = lam * μ1 / (1 + lam) ^ 2 := by
        field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      refine le_trans ?_ h6
      rw [le_div_iff₀ hs0]
      calc (1 + y) / 2 * (1 + lam) ^ 2 * s ≤ (1 + y) / 2 * s * s := by gcongr
        _ = s ^ 2 * ((1 + y) / 2) := by ring
        _ ≤ y := hsy
    have h8 : (lam / (1 + lam)) ^ 2 * μ2 * (a * lam ^ (α / (1 - α))) ≤ (y - 1) / 2 := by
      have h9 : μ2 ≤ 2 * c2 * (2 * x) ^ (2 - α) :=
        M2_le_rpow (by linarith) hc2 h (by positivity) hK2
      have h10 : (lam / (1 + lam)) ^ 2 ≤ lam ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_self hl.le (by linarith)) 2
      have hμ20 : 0 ≤ μ2 := ENNReal.toReal_nonneg
      calc _ ≤ lam ^ 2 * (2 * c2 * (2 * x) ^ (2 - α)) * (a * lam ^ (α / (1 - α))) := by gcongr
        _ = D * a * (lam ^ (2 : ℝ) * lam ^ (-γ * (2 - α)) * lam ^ (α / (1 - α))) := by
            rw [hx, show 2 * (ρ * lam ^ (-γ)) = 2 * ρ * lam ^ (-γ) by ring,
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hl.le _), ← Real.rpow_mul hl.le, hD,
              Real.rpow_two]
            ring
        _ = D * a := by
            rw [← Real.rpow_add hl, ← Real.rpow_add hl,
              show 2 + -γ * (2 - α) + α / (1 - α) = 0 by rw [hγ]; field_simp; ring,
              Real.rpow_zero, mul_one]
        _ = (y - 1) / 2 := by rw [ha]; field_simp
    linarith

end RegimeA

/-! ### Tails with exponent between one half and one: upper bounds -/

section RegimeB

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ν : Measure ℕ} [IsProbabilityMeasure ν] {ξ : List ℕ → Ω → ℕ}
  {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ}

private lemma bigM_one_le {ρ l Q Γ : ℝ} (hρ1 : ρ ≤ 1) (hl : 1 ≤ l) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ 4 * (ρ * l)) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ 1 + ρ * l) :
    bigM 1 Q Γ + 1 ≤ 300 * l ^ 2 * Real.exp (10 * ρ * l) := by
  have hρl : ρ * l ≤ l := mul_le_of_le_one_left (by linarith) hρ1
  have h1 : Real.exp (2 * ((1 : ℕ) : ℝ) * (Q + Γ)) ≤ 8 * Real.exp (10 * ρ * l) := by
    have h2 : Real.exp 2 ≤ 8 := by
      have h3 := Real.exp_one_lt_d9
      calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h3.le 2
        _ ≤ 8 := by norm_num
    calc _ ≤ Real.exp (2 + 10 * ρ * l) := Real.exp_le_exp.2 (by push_cast; linarith)
      _ = Real.exp 2 * Real.exp (10 * ρ * l) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hρ0 : 0 ≤ ρ * l := by linarith
  have he : 1 ≤ Real.exp (10 * ρ * l) := Real.one_le_exp (by linarith)
  have h4 : bigM 1 Q Γ ≤ 8 * Real.exp (10 * ρ * l) * (6 * l) * (6 * l) := by
    unfold bigM
    rw [pow_one]
    gcongr
    · linarith
    · linarith
  have h5 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  have h6 : 1 ≤ l ^ 2 * Real.exp (10 * ρ * l) := one_le_mul_of_one_le_of_one_le h5 he
  nlinarith

/-- The bound with isolated stars, in expectation. -/
private lemma surv_le_VII (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {lam : ℝ} (hlam : 0 < lam) {s0 Kc Ns : ℕ} {Q Γ L : ℝ}
    (hQ : Q = 4 * lam ^ 2 * Kc) (hΓ : Γ = 1 + lam ^ 2 * Kc) (hL : L = 8 * lam * (bigM 1 Q Γ + 1))
    (hs0 : L ^ 2 * s0 ≤ 1) (hNs : L ^ 2 * Ns ≤ 1)
    (hq : ENNReal.ofReal (bigM 1 Q Γ + 1) * (ENNReal.ofReal L * M1 ν Kc) ≤ 2⁻¹) (T : ℕ)
    (imm : Bool) :
    P {ω | {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite} ≤
      2 * ν (Set.Ioc Kc T) + ENNReal.ofReal (bigM 1 Q Γ + 1) * manyS ν T s0 Kc Ns := by
  set M := bigM 1 Q Γ with hM
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hΓ0 : 0 ≤ Γ := by rw [hΓ]; positivity
  have hM0 : 0 ≤ M := bigM_nonneg hQ0 hΓ0
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have h1 : ENNReal.ofReal L * M1 ν Kc ≤ 2⁻¹ := by
    refine le_trans ?_ hq
    refine le_mul_of_one_le_left' ?_
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set S := manyS ν T s0 Kc Ns with hS
  set N := ν (Set.Ioc Kc T) with hN
  refine le_of_forall_pow (C := 2⁻¹) (by simp) fun n => ?_
  have hpt : ∀ t : Tr, hitP (chU T) lam (n + 1) t ≤ (if Kc < t [] ∧ t [] ≤ T then 1 else 0) +
      ENNReal.ofReal M *
        (if t [] ≤ Kc then ENNReal.ofReal (VII (chU T) s0 Kc Ns L (n + 1) t) else 0) := by
    intro t
    have h2 := hitP_le_VII (ch := chU T) hlam hQ hΓ hL hs0 hNs (n + 1) t
    rw [← hM, ENNReal.ofReal_mul hM0] at h2
    by_cases ht : t [] ≤ Kc
    · rw [ite_eq_left ht]; exact h2.trans le_add_self
    · by_cases hT : t [] ≤ T
      · rw [ite_eq_left ⟨not_le.1 ht, hT⟩]
        exact (hitP_le_one _ _ _ _).trans le_self_add
      · have h3 : chU T t = ∅ := by simp [chU, hT]
        have hb : ¬ badT (chU T) s0 Kc Ns t := by simp [badT, nStar, h3]
        rw [VII, ite_eq_right hb, h3] at h2
        simp only [Finset.sum_empty, mul_zero, ENNReal.ofReal_zero] at h2
        exact h2.trans bot_le
  have hm1 : Measurable fun t : Tr => if Kc < t [] ∧ t [] ≤ T then (1 : ℝ≥0∞) else 0 :=
    (measurable_nat' fun k => if Kc < k ∧ k ≤ T then (1 : ℝ≥0∞) else 0).comp
      (measurable_pi_apply ([] : List ℕ))
  have hr : ∫⁻ t : Tr, (if Kc < t [] ∧ t [] ≤ T then (1 : ℝ≥0∞) else 0) ∂(treeLaw ν) = N := by
    rw [lintegral_root fun k => if Kc < k ∧ k ≤ T then 1 else 0, lintegral_ite_one]; rfl
  refine (surv_le hZ hlam T imm (Nat.succ_pos n)).trans ((lintegral_mono hpt).trans ?_)
  rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hr]
  set E := ∫⁻ t, ENNReal.ofReal (VII (chU T) s0 Kc Ns L n t) ∂(treeLaw ν) with hE
  have h5 : E ≤ 2 * (N + S) + 2⁻¹ ^ n := VII_int_le hL0 h1 n
  have hMM : ENNReal.ofReal M ≤ ENNReal.ofReal (M + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  calc N + ENNReal.ofReal M * _ ≤ N + ENNReal.ofReal M * (S + ENNReal.ofReal L * M1 ν Kc * E) :=
        add_le_add_right (mul_le_mul_right (VII_int_root hL0) _) _
    _ = N + ENNReal.ofReal M * S + ENNReal.ofReal M * (ENNReal.ofReal L * M1 ν Kc) * E := by
        rw [mul_add, mul_assoc (ENNReal.ofReal M), ← add_assoc]
    _ ≤ N + ENNReal.ofReal M * S + 2⁻¹ * (2 * (N + S) + 2⁻¹ ^ n) :=
        add_le_add_right (mul_le_mul' ((mul_le_mul_left hMM _).trans hq) h5) _
    _ = 2 * N + ENNReal.ofReal (M + 1) * S + 2⁻¹ * 2⁻¹ ^ n := by
        rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul,
          ENNReal.ofReal_add hM0 zero_le_one, ENNReal.ofReal_one]
        ring

/-- The upper bound with isolated stars. -/
private lemma regime_VII (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {α c2 η : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) (hc2 : 0 < c2)
    (h : ∀ k : ℕ, 1 ≤ k → ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 8) (hη2 : 2 * η < α - 1 / 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ Kc : ℕ,
      (Kc : ℝ) ≤ ρ * lam ^ (-2 : ℝ) * Real.log (1 / lam) → ∀ (T : ℕ) (imm : Bool),
        P {ω | {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite} ≤
          2 * ν (Set.Ioc Kc T) + ENNReal.ofReal (Real.exp (-lam ^ (-2 + 3 * η))) := by
  set a : ℝ := (α + 1 / 2) / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have ha1 : a < 1 := by rw [ha]; linarith
  have haα : a ≤ α := by rw [ha]; linarith
  set C : ℝ := c2 / (1 - a) with hC
  have hC0 : 0 < C := div_pos hc2 (by linarith)
  have he1 : 0 < (2 - 2 * η) * α - 2 * η := by nlinarith
  have he2 : 0 < 2 * a - 1 - 2 * η := by rw [ha]; linarith
  have h64 : (0 : ℝ) < 64 ^ α := by positivity
  refine ⟨η / 20, by positivity, by linarith, ?_⟩
  filter_upwards [ev_pos, ev_log_ge 1, ev_le (show (0 : ℝ) < 1 by norm_num),
    ev_rpow_log (show 0 < η / 2 by positivity) 2 (show (0 : ℝ) < 1 / 300 by norm_num),
    ev_rpow_log he1 1 (show 0 < 1 / (256 * (c2 * 64 ^ α)) by positivity),
    ev_rpow_log he2 (1 - a) (show 0 < 1 / (16 * C) by positivity),
    ev_rpow_log (show 0 < 2 - 2 * η by linarith) 1 (show 0 < 1 / 384 / η by positivity),
    ev_rpow (show 0 < 2 - 2 * η by linarith) (show (0 : ℝ) < 1 / 384 by norm_num),
    ev_rpow hη0 (show (0 : ℝ) < 1 / 384 by norm_num)]
    with lam hl hL1 hl1 g1 g2 g3 g4 g5 g6 Kc hKc T imm
  set l := Real.log (1 / lam) with hldef
  have hl0 : 0 < l := by linarith
  have hl2 : lam ^ (-2 : ℝ) = (lam ^ 2)⁻¹ := by rw [Real.rpow_neg hl.le, Real.rpow_two]
  have hKl : lam ^ 2 * (Kc : ℝ) ≤ η / 20 * l := by
    calc _ ≤ lam ^ 2 * (η / 20 * lam ^ (-2 : ℝ) * l) :=
          mul_le_mul_of_nonneg_left hKc (by positivity)
      _ = _ := by rw [hl2]; field_simp
  set Q : ℝ := 4 * lam ^ 2 * Kc with hQ
  set Γ : ℝ := 1 + lam ^ 2 * Kc with hΓ
  have hQ0 : 0 ≤ Q := by positivity
  have hΓ0 : 0 ≤ Γ := by positivity
  set M := bigM 1 Q Γ with hM
  have hM0 : 0 ≤ M := bigM_nonneg hQ0 hΓ0
  -- the potential of a star
  have hMle : M + 1 ≤ lam ^ (-η) := by
    refine (bigM_one_le (ρ := η / 20) (by linarith) hL1 hQ0 (by rw [hQ]; linarith) hΓ0
      (by rw [hΓ]; linarith)).trans ?_
    rw [show 10 * (η / 20) * l = η / 2 * l by ring, hldef, exp_mul_log hl, ← hldef]
    rw [Real.rpow_two] at g1
    have h1 : 300 * l ^ 2 * lam ^ (η / 2) ≤ 1 := by linarith
    calc 300 * l ^ 2 * lam ^ (-(η / 2)) =
          300 * l ^ 2 * lam ^ (η / 2) * lam ^ (-η) := by
          rw [mul_assoc (300 * l ^ 2), rpow_mul_rpow hl (show η / 2 + -η = -(η / 2) by ring)]
      _ ≤ 1 * lam ^ (-η) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hl.le _)
      _ = _ := one_mul _
  set L : ℝ := 8 * lam * (M + 1) with hL
  have hL0 : 0 ≤ L := by positivity
  have hLle : L ≤ 8 * lam ^ (1 - η) := by
    calc L ≤ 8 * lam * lam ^ (-η) := mul_le_mul_of_nonneg_left hMle (by positivity)
      _ = 8 * (lam ^ (1 : ℝ) * lam ^ (-η)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [rpow_mul_rpow hl (show 1 + -η = 1 - η by ring)]
  set x : ℝ := lam ^ (-2 + 2 * η) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hl _
  set s : ℕ := ⌊x / 64⌋₊ with hs
  have hs1 : (s : ℝ) ≤ x / 64 := Nat.floor_le (by positivity)
  have hs2 : x / 64 ≤ s + 1 := (Nat.lt_floor_add_one _).le
  have hLs : L ^ 2 * s ≤ 1 := by
    calc L ^ 2 * s ≤ (8 * lam ^ (1 - η)) ^ 2 * (x / 64) := by gcongr
      _ = (lam ^ (1 - η) * lam ^ (1 - η)) * lam ^ (-2 + 2 * η) := by rw [hx]; ring
      _ = 1 := by
          rw [← Real.rpow_add hl, ← Real.rpow_add hl,
            show 1 - η + (1 - η) + (-2 + 2 * η) = 0 by ring, Real.rpow_zero]
  -- the number of stars
  set p : ℝ := c2 * (x / 64) ^ (-α) with hp
  have hp0 : 0 < p := by positivity
  have hpe : p = c2 * 64 ^ α * lam ^ ((2 - 2 * η) * α) := by
    rw [hp, div_eq_mul_inv, Real.mul_rpow hx0.le (by norm_num), Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 64), inv_inv, hx, ← Real.rpow_mul hl.le,
      show (-2 + 2 * η) * -α = (2 - 2 * η) * α by ring]
    ring
  have hpν : ν (Set.Ioi s) ≤ ENNReal.ofReal p := Ioi_le (by linarith) hc2 h (by positivity) hs2
  have hS := manyS_le (ν := ν) (T := T) (Kc := Kc) (Ns := s) hp0 hpν
  have hpK : 2 * p * Kc ≤ x / 128 := by
    rw [Real.rpow_one, le_div_iff₀ (by positivity)] at g2
    have h1 : (Kc : ℝ) ≤ lam ^ (-2 : ℝ) * l := by
      refine hKc.trans ?_
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    calc 2 * p * Kc ≤ 2 * p * (lam ^ (-2 : ℝ) * l) := by gcongr
      _ = lam ^ ((2 - 2 * η) * α - 2 * η) * l * (256 * (c2 * 64 ^ α)) * (x / 128) := by
          have e : lam ^ ((2 - 2 * η) * α) * lam ^ (-2 : ℝ) =
              lam ^ ((2 - 2 * η) * α - 2 * η) * lam ^ (-2 + 2 * η) := by
            rw [← Real.rpow_add hl, ← Real.rpow_add hl]; congr 1; ring
          rw [hpe, hx]
          calc _ = 2 * (c2 * 64 ^ α) * l * (lam ^ ((2 - 2 * η) * α) * lam ^ (-2 : ℝ)) := by ring
            _ = _ := by rw [e]; ring
      _ ≤ 1 * (x / 128) := mul_le_mul_of_nonneg_right g2 (by positivity)
      _ = _ := one_mul _
  -- the slope of the recursion
  have hq : ENNReal.ofReal (M + 1) * (ENNReal.ofReal L * M1 ν Kc) ≤ 2⁻¹ := by
    have h1 : (Kc : ℝ) ≤ lam ^ (-2 : ℝ) * l := by
      refine hKc.trans ?_
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    have h2 := M1_le (ν := ν) ha0 ha1 haα hc2 h h1
    rw [le_div_iff₀ (by positivity)] at g3
    have h3 : (M + 1) * (L * (C * (lam ^ (-2 : ℝ) * l) ^ (1 - a))) ≤ 2⁻¹ := by
      calc _ ≤ lam ^ (-η) * (8 * lam ^ (1 - η) * (C * (lam ^ (-2 : ℝ) * l) ^ (1 - a))) := by gcongr
        _ = 8 * C * l ^ (1 - a) *
            (lam ^ (-η) * lam ^ (1 - η) * lam ^ (-2 * (1 - a))) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hl.le _) hl0.le, ← Real.rpow_mul hl.le]; ring
        _ = lam ^ (2 * a - 1 - 2 * η) * l ^ (1 - a) * (16 * C) / 2 := by
            rw [← Real.rpow_add hl, ← Real.rpow_add hl,
              show -η + (1 - η) + -2 * (1 - a) = 2 * a - 1 - 2 * η by ring]
            ring
        _ ≤ _ := by linarith
    calc _ ≤ ENNReal.ofReal (M + 1) * (ENNReal.ofReal L *
          ENNReal.ofReal (C * (lam ^ (-2 : ℝ) * l) ^ (1 - a))) := by gcongr
      _ = ENNReal.ofReal ((M + 1) * (L * (C * (lam ^ (-2 : ℝ) * l) ^ (1 - a)))) := by
          rw [← ENNReal.ofReal_mul hL0, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal 2⁻¹ := ENNReal.ofReal_le_ofReal h3
      _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
  refine (surv_le_VII hZ hl hQ hΓ hL hLs hLs hq T imm).trans (add_le_add_right ?_ _)
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hMle) hS).trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← exp_mul_log hl, ← hldef, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  -- the exponents
  have hz : lam ^ (2 - 2 * η) * x = 1 := by
    rw [hx, rpow_mul_rpow hl (show 2 - 2 * η + (-2 + 2 * η) = 0 by ring), Real.rpow_zero]
  have k1 : η * l ≤ x / 384 := by
    rw [Real.rpow_one, div_div, le_div_iff₀ (by positivity)] at g4
    calc η * l = lam ^ (2 - 2 * η) * l * η * x := by
          rw [show lam ^ (2 - 2 * η) * l * η * x = lam ^ (2 - 2 * η) * x * (η * l) by ring, hz,
            one_mul]
      _ ≤ 1 / 384 * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
      _ = _ := by ring
  have k2 : 1 ≤ x / 384 := by
    calc (1 : ℝ) = lam ^ (2 - 2 * η) * x := hz.symm
      _ ≤ 1 / 384 * x := mul_le_mul_of_nonneg_right g5 hx0.le
      _ = _ := by ring
  have k3 : lam ^ (-2 + 3 * η) ≤ x / 384 := by
    calc lam ^ (-2 + 3 * η) = lam ^ η * x := by
          rw [hx, rpow_mul_rpow hl (show η + (-2 + 2 * η) = -2 + 3 * η by ring)]
      _ ≤ 1 / 384 * x := mul_le_mul_of_nonneg_right g6 hx0.le
      _ = _ := by ring
  linarith

/-- The exponential smallness of a stretched exponential. -/
private lemma ev_exp_le {b : ℝ} (hb : 0 < b) (C q : ℝ) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), Real.exp (-lam ^ (-b)) ≤ lam ^ C * Real.log (1 / lam) ^ (-q) := by
  filter_upwards [ev_pos, ev_log_ge 1, ev_rpow_log one_pos q one_pos,
    ev_rpow_log hb 1 (show 0 < 1 / (|C| + 2) by positivity)] with lam hl hL1 h1 h2
  set l := Real.log (1 / lam) with hldef
  have hl0 : 0 < l := by linarith
  have hlq : 0 < l ^ q := Real.rpow_pos_of_pos hl0 q
  have h3 : lam ≤ l ^ (-q) := by
    rw [Real.rpow_neg hl0.le, ← one_div, le_div_iff₀ hlq]; simpa using h1
  have hlb : 0 < lam ^ b := Real.rpow_pos_of_pos hl b
  have h4 : (|C| + 1) * l ≤ lam ^ (-b) := by
    rw [Real.rpow_one, le_div_iff₀ (by positivity)] at h2
    rw [Real.rpow_neg hl.le, ← one_div, le_div_iff₀ hlb]
    nlinarith [mul_pos hlb hl0]
  calc Real.exp (-lam ^ (-b)) ≤ Real.exp ((-(C + 1)) * l) := by
        refine Real.exp_le_exp.2 ?_
        have : (C + 1) * l ≤ (|C| + 1) * l :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hl0.le
        linarith
    _ = lam ^ C * lam := by
        rw [hldef, exp_mul_log hl, neg_neg, Real.rpow_add hl, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hl.le _)

/-- The upper bound for tail exponents between one half and one. -/
private lemma regime_upB (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {α c2 : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) (hc2 : 0 < c2)
    (h : ∀ k : ℕ, 1 ≤ k → ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ (T : ℕ) (imm : Bool),
      survProb P ξ arrT recT T imm lam ≤ b * (lam ^ (2 * α) * Real.log (1 / lam) ^ (-α)) := by
  set η : ℝ := min (1 / 8) ((α - 1 / 2) / 4) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have hη1 : η ≤ 1 / 8 := min_le_left _ _
  have hη2 : 2 * η < α - 1 / 2 := by
    have : η ≤ (α - 1 / 2) / 4 := min_le_right _ _
    linarith
  obtain ⟨ρ, hρ0, -, hev⟩ := regime_VII hZ hα hα1 hc2 h hη0 hη1 hη2
  refine ⟨2 * (c2 * ρ ^ (-α)) + 1, by positivity, ?_⟩
  filter_upwards [hev, ev_pos, ev_log_ge 1,
    ev_exp_le (show 0 < 2 - 3 * η by linarith) (2 * α) α]
    with lam h1 hl hL1 h2 T imm
  set l := Real.log (1 / lam) with hldef
  have hl0 : 0 < l := by linarith
  set x : ℝ := ρ * lam ^ (-2 : ℝ) * l with hx
  have hx0 : 0 < x := by positivity
  have h3 := h1 ⌊x⌋₊ (Nat.floor_le hx0.le) T imm
  refine survProb_le (by positivity) (h3.trans ?_)
  have h4 : ν (Set.Ioc ⌊x⌋₊ T) ≤ ENNReal.ofReal (c2 * x ^ (-α)) :=
    (measure_mono Set.Ioc_subset_Ioi_self).trans
      (Ioi_le (by linarith) hc2 h hx0 (Nat.lt_floor_add_one _).le)
  have h5 : x ^ (-α) = ρ ^ (-α) * (lam ^ (2 * α) * l ^ (-α)) := by
    rw [hx, mul_assoc, Real.mul_rpow hρ0.le (by positivity), Real.mul_rpow (by positivity) hl0.le,
      ← Real.rpow_mul hl.le, show -2 * -α = 2 * α by ring]
  have h6 : Real.exp (-lam ^ (-2 + 3 * η)) ≤ lam ^ (2 * α) * l ^ (-α) := by
    rwa [show -2 + 3 * η = -(2 - 3 * η) by ring]
  calc _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (c2 * x ^ (-α)) +
        ENNReal.ofReal (lam ^ (2 * α) * l ^ (-α)) := by
        refine add_le_add (mul_le_mul' (by simp) h4) (ENNReal.ofReal_le_ofReal h6)
    _ = ENNReal.ofReal (2 * (c2 * x ^ (-α)) + lam ^ (2 * α) * l ^ (-α)) := by
        rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = _ := by rw [h5]; congr 1; ring

end RegimeB

/-! ### Tails with exponent above one half: lower bounds -/

section RegimeLow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure ℕ} [IsProbabilityMeasure ν] {ξ : List ℕ → Ω → ℕ}
  {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ}

/-- The probability of a star, for a wide window of offspring counts. -/
private lemma window_ge {α c1 c2 : ℝ} (hα : 0 < α) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h : ∀ k : ℕ, 1 ≤ k → c1 * (k : ℝ) ^ (-α) ≤ ν.real (Set.Ici k) ∧
      ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) {B x : ℝ} (hB : c2 * B ^ (-α) ≤ c1 * 2 ^ (-α) / 2)
    (hB0 : 2 ≤ B) (hx : 1 ≤ x) :
    c1 * 2 ^ (-α) / 2 * x ^ (-α) ≤ ν.real (Set.Icc ⌈x⌉₊ ⌈B * x⌉₊) := by
  have hx0 : 0 < x := by linarith
  have hB' : 0 < B := by linarith
  set K0 := ⌈x⌉₊ with hK0
  set K := ⌈B * x⌉₊ with hK
  have h1 : x ≤ K0 := Nat.le_ceil _
  have h2 : (K0 : ℝ) ≤ 2 * x := (Nat.ceil_lt_add_one hx0.le).le.trans (by linarith)
  have h3 : B * x ≤ K := Nat.le_ceil _
  have h4 : K0 ≤ K := Nat.ceil_mono (by nlinarith)
  have h5 : 1 ≤ K0 := Nat.one_le_ceil_iff.2 hx0
  have h6 : Set.Icc K0 K = Set.Ici K0 \ Set.Ici (K + 1) := by
    ext k; simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Ici]; omega
  rw [h6, measureReal_sdiff (Set.Ici_subset_Ici.2 (by omega)) MeasurableSet.of_discrete]
  have h7 := (h K0 h5).1
  have h8 := (h (K + 1) (by omega)).2
  have hK0p : (0 : ℝ) < K0 := by linarith
  have h9 : 2 ^ (-α) * x ^ (-α) ≤ (K0 : ℝ) ^ (-α) := by
    rw [← Real.mul_rpow zero_le_two hx0.le]
    exact Real.rpow_le_rpow_of_nonpos hK0p h2 (by linarith)
  have h10 : ((K + 1 : ℕ) : ℝ) ^ (-α) ≤ B ^ (-α) * x ^ (-α) := by
    rw [← Real.mul_rpow hB'.le hx0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  have hxa : 0 < x ^ (-α) := Real.rpow_pos_of_pos hx0 _
  have h11 : c1 * (2 ^ (-α) * x ^ (-α)) ≤ c1 * (K0 : ℝ) ^ (-α) :=
    mul_le_mul_of_nonneg_left h9 hc1.le
  have h12 : c2 * ((K + 1 : ℕ) : ℝ) ^ (-α) ≤ c2 * (B ^ (-α) * x ^ (-α)) :=
    mul_le_mul_of_nonneg_left h10 hc2.le
  have h13 : c2 * B ^ (-α) * x ^ (-α) ≤ c1 * 2 ^ (-α) / 2 * x ^ (-α) :=
    mul_le_mul_of_nonneg_right hB hxa.le
  linarith

/-- The lower bound with stars, for a scale `X` of the stars and paths of length `r`. -/
private lemma regime_low (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {α c1 c2 : ℝ} (hα : 0 < α) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h : ∀ k : ℕ, 1 ≤ k → c1 * (k : ℝ) ^ (-α) ≤ ν.real (Set.Ici k) ∧
      ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) {L : ℕ} {η : ℝ} (hη : 0 < η)
    (hμ : 1 + 2 * η ≤ (M1 ν L).toReal) {ρ q : ℝ} (hρ : 0 < ρ) (hq : 0 ≤ q) {r : ℝ → ℕ}
    (hr1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 72 * ((6 + 4 * r lam) * Real.log (1 / lam)) ≤
      ρ * Real.log (1 / lam) ^ q)
    (hr2 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 28 ≤ (ρ * (lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ q)) *
      ((1 + η) ^ r lam * (c1 * 2 ^ (-α) / 2 *
        (ρ * (lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ q)) ^ (-α)))) :
    ∃ ρ2 a : ℝ, 0 < ρ2 ∧ 0 < a ∧ ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ (T : ℕ) (imm : Bool),
      ρ2 * (lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ q) ≤ T →
        a * (lam ^ (2 * α) * Real.log (1 / lam) ^ (-(q * α))) ≤
          survProb P ξ arrT recT T imm lam := by
  have hc12 : c1 ≤ c2 := by
    have h1 := h 1 le_rfl
    have h2 := h1.1.trans h1.2
    simpa using h2
  set B : ℝ := 2 * (2 * c2 / c1) ^ (1 / α) with hB
  have hB0 : 2 ≤ B := by
    have h1 : 1 ≤ (2 * c2 / c1) ^ (1 / α) :=
      Real.one_le_rpow (by rw [le_div_iff₀ hc1]; linarith) (by positivity)
    rw [hB]; linarith
  have hBα : c2 * B ^ (-α) ≤ c1 * 2 ^ (-α) / 2 := by
    refine le_of_eq ?_
    rw [hB, Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul (by positivity),
      show 1 / α * -α = -1 by field_simp, Real.rpow_neg_one]
    field_simp
  set κ : ℝ := η / ((1 + 2 * η) * (L + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκL : (1 + 2 * η) * (L * κ) ≤ η := by
    have h1 : (1 + 2 * η) * (L * κ) = η * (L / (L + 1)) := by rw [hκ]; field_simp
    rw [h1]
    exact mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).2 (by linarith))
  set g1 : ℝ := c1 * 2 ^ (-α) / 2 with hg1
  have hg10 : 0 < g1 := by positivity
  refine ⟨B * ρ, g1 * ρ ^ (-α) / 8, by positivity, by positivity, ?_⟩
  -- the scale of the stars tends to infinity
  have hX : ∀ M : ℝ, ∀ᶠ lam in 𝓝[>] (0 : ℝ), M ≤ ρ * (lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ q) := by
    intro M
    filter_upwards [ev_pos, ev_log_ge 1, ev_rpow_ge two_pos (max M 0 / ρ)] with lam h1 h2 h3
    rw [div_le_iff₀ hρ] at h3
    have h4 : 1 ≤ Real.log (1 / lam) ^ q := Real.one_le_rpow h2 hq
    have h5 : 0 ≤ lam ^ (-2 : ℝ) := Real.rpow_nonneg h1.le _
    calc M ≤ max M 0 := le_max_left _ _
      _ ≤ ρ * (lam ^ (-2 : ℝ) * 1) := by linarith
      _ ≤ _ := by gcongr
  filter_upwards [ev_pos, ev_log_ge 1, ev_le (show (0 : ℝ) < 1 by norm_num), hr1, hr2, hX 1,
    hX (L : ℝ), hX (14 / κ), hX ((8 * c2) ^ (1 / α))]
    with lam hl hL1 hl1 k1 k2 k3 k4 k5 k6 T imm hT
  set l := Real.log (1 / lam) with hldef
  have hl0 : 0 < l := by linarith
  set x : ℝ := ρ * (lam ^ (-2 : ℝ) * l ^ q) with hx
  have hx0 : 0 < x := by linarith
  have hlam2 : lam ^ 2 * x = ρ * l ^ q := by
    rw [hx, Real.rpow_neg hl.le, Real.rpow_two]; field_simp
  set K0 := ⌈x⌉₊ with hK0
  set K := ⌈B * x⌉₊ with hK
  have hxK0 : x ≤ K0 := Nat.le_ceil _
  have hKT : K ≤ T := Nat.ceil_le.2 (by rw [hx]; linarith)
  have hxB : x ≤ B * x := by nlinarith
  have hLK : L ≤ K := by
    have : (L : ℝ) ≤ K := k4.trans (hxB.trans (Nat.le_ceil _))
    exact_mod_cast this
  have hw := window_ge (ν := ν) hα hc1 hc2 h hBα hB0 k3
  rw [← hg1, ← hK0, ← hK] at hw
  set g := ν.real (Set.Icc K0 K) with hg
  have hlK : 72 * ((6 + 4 * r lam) * l) ≤ lam ^ 2 * K0 := by
    calc _ ≤ ρ * l ^ q := k1
      _ = lam ^ 2 * x := hlam2.symm
      _ ≤ _ := by gcongr
  have hrr : (0 : ℝ) ≤ r lam := Nat.cast_nonneg _
  have hrl : 0 ≤ (r lam : ℝ) * l := by positivity
  have c24 : 24 ≤ lam ^ 2 * K0 := by nlinarith
  have cε : 96 * Real.exp (-(lam ^ 2 * K0 / 72)) ≤ lam * (lam / 8) ^ r lam := by
    have e0 : Real.log lam = -l := by rw [hldef, one_div, Real.log_inv, neg_neg]
    have e1 : lam = Real.exp (-l) := by rw [← e0, Real.exp_log hl]
    have h8 : Real.exp (-3) ≤ 1 / 8 := by
      rw [Real.exp_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc (8 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h4 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h96 : (96 : ℝ) ≤ Real.exp 5 := by
      have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc (96 : ℝ) ≤ 2.7 ^ 5 := by norm_num
        _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h4 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    have h1 : Real.exp (-(4 * l)) ≤ lam / 8 := by
      calc _ ≤ Real.exp (-l + -3) := Real.exp_le_exp.2 (by linarith)
        _ = lam * Real.exp (-3) := by rw [Real.exp_add, ← e1]
        _ ≤ lam * (1 / 8) := mul_le_mul_of_nonneg_left h8 hl.le
        _ = _ := by ring
    calc _ ≤ Real.exp 5 * Real.exp (-(lam ^ 2 * K0 / 72)) := by gcongr
      _ = Real.exp (5 + -(lam ^ 2 * K0 / 72)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-l + r lam * (-(4 * l))) := Real.exp_le_exp.2 (by nlinarith)
      _ = lam * Real.exp (-(4 * l)) ^ r lam := by rw [Real.exp_add, ← e1, Real.exp_nat_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h1 _) hl.le
  have cK : ν (Set.Ioi K) ≤ 8⁻¹ := by
    have h1 := Ioi_le (ν := ν) hα hc2 (fun k hk => (h k hk).2) hx0
      (hxB.trans ((Nat.le_ceil _).trans (by linarith : ((K : ℕ) : ℝ) ≤ K + 1)))
    refine h1.trans ?_
    have h2 : c2 * x ^ (-α) ≤ 8⁻¹ := by
      calc c2 * x ^ (-α) ≤ c2 * ((8 * c2) ^ (1 / α)) ^ (-α) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) k6 (by linarith)) hc2.le
        _ = 8⁻¹ := by
            rw [← Real.rpow_mul (by positivity), show 1 / α * -α = -1 by field_simp,
              Real.rpow_neg_one]
            field_simp
    calc _ ≤ ENNReal.ofReal 8⁻¹ := ENNReal.ofReal_le_ofReal h2
      _ = 8⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have c14 : 14 ≤ K0 * min ((1 + η) ^ r lam * (g / 2)) κ := by
    have hK0p : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
    rw [mul_min_of_nonneg _ _ hK0p]
    refine le_min ?_ ?_
    · have h1 : x * ((1 + η) ^ r lam * (g1 * x ^ (-α))) ≤ K0 * ((1 + η) ^ r lam * g) := by gcongr
      linarith
    · calc (14 : ℝ) = 14 / κ * κ := by field_simp
        _ ≤ K0 * κ := by gcongr; exact k5.trans hxK0
  refine le_survProb (le_surv hZ hl hKT imm fun n hn => ?_)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (le_hitP_int_B hl hl1 hLK c24 cε hη hκ0 hμ hκL cK c14 hn)
  calc g1 * ρ ^ (-α) / 8 * (lam ^ (2 * α) * l ^ (-(q * α))) = g1 * x ^ (-α) / 8 := by
        rw [hx, Real.mul_rpow hρ.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hl.le, ← Real.rpow_mul hl0.le, show -2 * -α = 2 * α by ring,
          show q * -α = -(q * α) by ring]
        ring
    _ ≤ g / 8 := by linarith

/-- A truncated mean above one. -/
private lemma exists_supercritical (hm : 1 < ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) :
    ∃ (L : ℕ) (η : ℝ), 0 < η ∧ 1 + 2 * η ≤ (M1 ν L).toReal := by
  obtain ⟨L, hL⟩ := exists_M1_gt hm
  have h1 : 1 < (M1 ν L).toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top (M1_ne_top L)).2 hL
    simpa using this
  exact ⟨L, ((M1 ν L).toReal - 1) / 2, by linarith, by linarith⟩

/-- The lower bound for tail exponents between one half and one. -/
private lemma regime_lowB (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {α c1 c2 : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hc1 : 0 < c1)
    (hc2 : 0 < c2) (h : ∀ k : ℕ, 1 ≤ k → c1 * (k : ℝ) ^ (-α) ≤ ν.real (Set.Ici k) ∧
      ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) (hm : 1 < ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) :
    ∃ ρ2 a : ℝ, 0 < ρ2 ∧ 0 < a ∧ ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ (T : ℕ) (imm : Bool),
      ρ2 * (lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ (1 : ℝ)) ≤ T →
        a * (lam ^ (2 * α) * Real.log (1 / lam) ^ (-(1 * α))) ≤
          survProb P ξ arrT recT T imm lam := by
  obtain ⟨L, η, hη, hμ⟩ := exists_supercritical hm
  set g1 : ℝ := c1 * 2 ^ (-α) / 2 with hg1
  have hg10 : 0 < g1 := by positivity
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (28 / g1) (show 1 < 1 + η by linarith)
  rw [div_lt_iff₀ hg10] at hr
  refine regime_low hZ hα hc1 hc2 h hη hμ (ρ := 72 * (6 + 4 * r)) (q := 1) (r := fun _ => r)
    (by positivity) zero_le_one ?_ ?_
  · filter_upwards with lam
    rw [Real.rpow_one]; linarith
  · filter_upwards [ev_pos, ev_log_ge 1, ev_le (show (0 : ℝ) < 1 by norm_num)] with lam hl hL1 hl1
    rw [Real.rpow_one, ← hg1]
    set x : ℝ := 72 * (6 + 4 * (r : ℝ)) * (lam ^ (-2 : ℝ) * Real.log (1 / lam)) with hx
    have h1 : 1 ≤ lam ^ (-2 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by norm_num)
    have hx1 : 1 ≤ x := by
      have h2 : 1 ≤ lam ^ (-2 : ℝ) * Real.log (1 / lam) := one_le_mul_of_one_le_of_one_le h1 hL1
      have h3 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      rw [hx]; nlinarith
    have hx0 : 0 < x := by linarith
    have h4 : 1 ≤ x * x ^ (-α) := by
      nth_rewrite 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx0]
      exact Real.one_le_rpow hx1 (by linarith)
    calc (28 : ℝ) ≤ (1 + η) ^ r * g1 * 1 := by linarith
      _ ≤ (1 + η) ^ r * g1 * (x * x ^ (-α)) := by gcongr
      _ = _ := by ring

/-- The lower bound for tail exponents above one. -/
private lemma regime_lowC (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {α c1 c2 : ℝ} (hα : 1 < α) (hc1 : 0 < c1)
    (hc2 : 0 < c2) (h : ∀ k : ℕ, 1 ≤ k → c1 * (k : ℝ) ^ (-α) ≤ ν.real (Set.Ici k) ∧
      ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) (hm : 1 < ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) :
    ∃ ρ2 a : ℝ, 0 < ρ2 ∧ 0 < a ∧ ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ (T : ℕ) (imm : Bool),
      ρ2 * (lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ (2 : ℝ)) ≤ T →
        a * (lam ^ (2 * α) * Real.log (1 / lam) ^ (-(2 * α))) ≤
          survProb P ξ arrT recT T imm lam := by
  obtain ⟨L, η, hη, hμ⟩ := exists_supercritical hm
  set g1 : ℝ := c1 * 2 ^ (-α) / 2 with hg1
  have hg10 : 0 < g1 := by positivity
  have hlη : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  set D : ℝ := (2 * (α - 1) + 1) / Real.log (1 + η) with hD
  have hD0 : 0 < D := by have := sub_pos.2 hα; positivity
  set ρ : ℝ := 72 * (10 + 4 * D) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine regime_low hZ (by linarith) hc1 hc2 h hη hμ (ρ := ρ) (q := 2)
    (r := fun lam => ⌈D * Real.log (1 / lam)⌉₊) hρ0 zero_le_two ?_ ?_
  · filter_upwards [ev_log_ge 1] with lam hL1
    set l := Real.log (1 / lam) with hldef
    have h1 : (⌈D * l⌉₊ : ℝ) ≤ D * l + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    rw [Real.rpow_two]
    have h2 : 6 + 4 * (⌈D * l⌉₊ : ℝ) ≤ (10 + 4 * D) * l := by nlinarith
    have h3 : (6 + 4 * (⌈D * l⌉₊ : ℝ)) * l ≤ (10 + 4 * D) * l * l :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    rw [hρ]; nlinarith
  · filter_upwards [ev_pos, ev_log_ge 1, ev_rpow_log one_pos (2 * (α - 1))
      (show 0 < g1 * ρ ^ (1 - α) / 28 by positivity)] with lam hl hL1 h1
    set l := Real.log (1 / lam) with hldef
    have hl0 : 0 < l := by linarith
    rw [← hg1, Real.rpow_two]
    set X : ℝ := lam ^ (-2 : ℝ) * l ^ 2 with hX
    have hX0 : 0 < X := by positivity
    have h2 : lam ^ (-(2 * (α - 1) + 1)) ≤ (1 + η) ^ ⌈D * l⌉₊ := by
      rw [← exp_mul_log hl, ← hldef, ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
      refine Real.exp_le_exp.2 ?_
      have h3 : D * l ≤ ⌈D * l⌉₊ := Nat.le_ceil _
      calc (2 * (α - 1) + 1) * l = Real.log (1 + η) * (D * l) := by rw [hD]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hlη.le
    have h4 : ρ * X * (ρ * X) ^ (-α) =
        ρ ^ (1 - α) * (lam ^ (2 * (α - 1)) * (l ^ (2 * (α - 1)))⁻¹) := by
      nth_rewrite 1 [← Real.rpow_one (ρ * X)]
      rw [← Real.rpow_add (by positivity), show 1 + -α = 1 - α by ring,
        Real.mul_rpow (x := ρ) (y := X) hρ0.le hX0.le, hX,
        Real.mul_rpow (x := lam ^ (-2 : ℝ)) (y := l ^ 2) (by positivity) (by positivity),
        ← Real.rpow_mul hl.le, ← Real.rpow_two, ← Real.rpow_mul hl0.le,
        show -2 * (1 - α) = 2 * (α - 1) by ring, show 2 * (1 - α) = -(2 * (α - 1)) by ring,
        Real.rpow_neg hl0.le]
    have hlq : 0 < l ^ (2 * (α - 1)) := Real.rpow_pos_of_pos hl0 _
    have h5 : lam ^ (2 * (α - 1)) * lam ^ (-(2 * (α - 1) + 1)) = lam⁻¹ := by
      rw [rpow_mul_rpow hl (show 2 * (α - 1) + -(2 * (α - 1) + 1) = -1 by ring), Real.rpow_neg_one]
    rw [Real.rpow_one, le_div_iff₀ (by norm_num)] at h1
    calc (28 : ℝ) = 28 * (lam * l ^ (2 * (α - 1))) * (lam⁻¹ * (l ^ (2 * (α - 1)))⁻¹) := by
          field_simp
      _ ≤ g1 * ρ ^ (1 - α) * (lam⁻¹ * (l ^ (2 * (α - 1)))⁻¹) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = lam ^ (-(2 * (α - 1) + 1)) * (g1 * (ρ * X * (ρ * X) ^ (-α))) := by
          rw [h4, ← h5]; ring
      _ ≤ (1 + η) ^ ⌈D * l⌉₊ * (g1 * (ρ * X * (ρ * X) ^ (-α))) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring

end RegimeLow

/-! ### Tails with exponent above one: upper bounds -/

section RegimeC

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ν : Measure ℕ} [IsProbabilityMeasure ν] {ξ : List ℕ → Ω → ℕ}
  {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ}

/-- The mean is finite. -/
private lemma exists_mn_le {α c2 : ℝ} (hα : 1 < α) (hc2 : 0 < c2)
    (h : ∀ k : ℕ, 1 ≤ k → ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) :
    ∃ m : ℝ, 0 ≤ m ∧ mn ν ≤ ENNReal.ofReal m := by
  have hs : Summable fun j : ℕ => ((j : ℝ) + 1) ^ (-α) := by
    have h1 := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show -α < -1 by linarith))
    simpa using h1
  have hS0 : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ (-α) := tsum_nonneg fun j => by positivity
  refine ⟨c2 * ∑' j : ℕ, ((j : ℝ) + 1) ^ (-α), by positivity, ?_⟩
  by_contra hcon
  obtain ⟨L, hL⟩ := exists_M1_gt (not_le.1 hcon)
  refine absurd hL (not_lt.2 ((M1_le_sum L).trans (ENNReal.ofReal_le_ofReal ?_)))
  calc _ ≤ ∑ j ∈ Finset.range L, c2 * ((j : ℝ) + 1) ^ (-α) := by
        refine Finset.sum_le_sum fun j _ => (h (j + 1) (by omega)).trans (le_of_eq ?_)
        push_cast; rfl
    _ = c2 * ∑ j ∈ Finset.range L, ((j : ℝ) + 1) ^ (-α) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun j _ => by positivity) hc2.le

/-- Powers with a logarithmic number of factors. -/
private lemma pow_ceil_le {W η l : ℝ} (hW : 1 ≤ W) (hη : 0 ≤ η) (hl : 0 ≤ l) {j n : ℕ}
    (hn : n ≤ j * ⌈η * l⌉₊) : W ^ n ≤ Real.exp (Real.log W * j * (η * l + 1)) := by
  have h1 : (n : ℝ) ≤ j * (η * l + 1) := by
    calc (n : ℝ) ≤ j * (⌈η * l⌉₊ : ℝ) := by exact_mod_cast hn
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le
          (Nat.cast_nonneg j)
  have hlW : 0 ≤ Real.log W := Real.log_nonneg hW
  calc W ^ n = Real.exp (Real.log W * n) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    _ ≤ _ := Real.exp_le_exp.2 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hlW)

private lemma exp_nat_ge (n : ℕ) : (2.7 : ℝ) ^ n ≤ Real.exp n := by
  have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  calc (2.7 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h4 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

/-- The size of the potential of `k` stars. -/
private lemma bigM_exp_le (k : ℕ) {ρ l Q : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hl : 1 ≤ l)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 8 * ρ * l ^ 2 + 1) : bigM k Q 1 + 2 * k + 3 ≤
      Real.exp (16 * k * ρ * l ^ 2 + 4 * k + (2 * k + 4) + (k + 1) * (l + 4)) := by
  have hl0 : 0 ≤ l := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl1 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  have hρl : ρ * l ^ 2 ≤ l ^ 2 := mul_le_of_le_one_left (by positivity) hρ1
  set z : ℝ := l ^ 2 with hz
  have h2 : 11 * z ≤ Real.exp (l + 4) := by
    have h3 : z ≤ 2 * Real.exp l := by
      have := Real.quadratic_le_exp_of_nonneg hl0
      linarith
    have h4 : (22 : ℝ) ≤ Real.exp 4 := by
      have := exp_nat_ge 4
      norm_num at this ⊢
      linarith
    rw [Real.exp_add]
    calc 11 * z ≤ Real.exp l * 22 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos l).le
  set Y : ℝ := Real.exp (16 * k * ρ * z + 4 * k) with hY
  have h3 : bigM k Q 1 ≤ Y * (11 * z) ^ (k + 1) := by
    have hh : 2 * (k : ℝ) * (Q + 1) ≤ 16 * k * ρ * z + 4 * k := by
      calc 2 * (k : ℝ) * (Q + 1) ≤ 2 * (k : ℝ) * (8 * ρ * z + 1 + 1) := by gcongr
        _ = _ := by ring
    have a1 : Real.exp (2 * (k : ℝ) * (Q + 1)) ≤ Y := Real.exp_le_exp.2 hh
    have a2 : (Q + 2) ^ k ≤ (11 * z) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have a3 : Q + 1 ≤ 11 * z := by linarith
    unfold bigM
    rw [pow_succ (11 * z) k, ← mul_assoc]
    exact mul_le_mul (mul_le_mul a1 a2 (by positivity) (Real.exp_pos _).le) a3 (by linarith)
      (by positivity)
  have h4 : 1 ≤ Y * (11 * z) ^ (k + 1) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (one_le_pow₀ (by linarith))
  have h5 : 2 * (k : ℝ) + 4 ≤ Real.exp (2 * k + 4) := by
    have := Real.add_one_le_exp (2 * (k : ℝ) + 4); linarith
  calc bigM k Q 1 + 2 * k + 3 ≤ (2 * k + 4) * (Y * (11 * z) ^ (k + 1)) := by
        have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * (k : ℝ) + 3 by linarith)
        linarith
    _ ≤ Real.exp (2 * k + 4) * (Y * Real.exp (l + 4) ^ (k + 1)) := by gcongr
    _ = _ := by
        rw [← Real.exp_nat_mul, hY, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring

/-- The comparison of the exponents for trees with few stars. -/
private lemma III_arith {k η ρ l w C E : ℝ} (hk0 : 0 ≤ k) (hw : 0 ≤ w)
    (hl : 1 ≤ l) (hρk : 16 * k * ρ ≤ η / 4)
    (hE : E = 4 * k + (2 * k + 4) + 5 * (k + 1) + w * (k + 1) * (η + 1) + |C|)
    (hLE : 4 * E ≤ l * η) :
    16 * k * ρ * l ^ 2 + 4 * k + (2 * k + 4) + (k + 1) * (l + 4) +
      (-(η * l ^ 2 / 2) + w * (k + 1) * (η * l + 1)) ≤ -C * l := by
  have hl0 : 0 ≤ l := by linarith
  have k1 : 16 * k * ρ * l ^ 2 ≤ η / 4 * l ^ 2 := mul_le_mul_of_nonneg_right hρk (by positivity)
  have k2 : 4 * E * l ≤ l * η * l := mul_le_mul_of_nonneg_right hLE hl0
  have k3 : 4 * k + (2 * k + 4) ≤ (4 * k + (2 * k + 4)) * l :=
    le_mul_of_one_le_right (by positivity) hl
  have k4 : (k + 1) * (l + 4) ≤ (k + 1) * (5 * l) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k5 : w * (k + 1) * (η * l + 1) ≤ w * (k + 1) * ((η + 1) * l) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k6 : C * l ≤ |C| * l := mul_le_mul_of_nonneg_right (le_abs_self C) hl0
  have k7 : E * l = (4 * k + (2 * k + 4)) * l + (k + 1) * (5 * l) +
      w * (k + 1) * ((η + 1) * l) + |C| * l := by rw [hE]; ring
  linarith

/-- The bound for trees with few stars is small when the stars are not too large. -/
private lemma III_small (k : ℕ) {η W : ℝ} (hη : 0 < η) (hW : 1 ≤ W) (C : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ K : ℕ,
      (K : ℝ) ≤ ρ * (lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ 2) →
        ∀ n ≤ (k + 1) * ⌈η * Real.log (1 / lam)⌉₊,
          (bigM k (8 * lam ^ 2 * K + 1) 1 + 2 * k + 3) *
            ((8 * lam) ^ ⌈η * Real.log (1 / lam)⌉₊ * W ^ n) ≤ lam ^ C := by
  have hlW : 0 ≤ Real.log W := Real.log_nonneg hW
  set E : ℝ := 4 * k + (2 * k + 4) + 5 * (k + 1) + Real.log W * (k + 1) * (η + 1) + |C| with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨min 1 (η / (64 * (k + 1))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  filter_upwards [ev_pos, ev_log_ge 6, ev_log_ge (4 * E / η)] with lam hl hL6 hLE K hK n hn
  set ρ := min 1 (η / (64 * ((k : ℝ) + 1))) with hρ
  set l := Real.log (1 / lam) with hldef
  have hl0 : 0 < l := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ0 : 0 < ρ := lt_min one_pos (by positivity)
  have hρk : 16 * k * ρ ≤ η / 4 := by
    have h1 : ρ ≤ η / (64 * ((k : ℝ) + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hk0 hρ0.le]
  set Q : ℝ := 8 * lam ^ 2 * K + 1 with hQ
  have hQ1 : Q ≤ 8 * ρ * l ^ 2 + 1 := by
    have h1 : lam ^ 2 * (K : ℝ) ≤ ρ * l ^ 2 := by
      calc _ ≤ lam ^ 2 * (ρ * (lam ^ (-2 : ℝ) * l ^ 2)) :=
            mul_le_mul_of_nonneg_left hK (by positivity)
        _ = _ := by rw [Real.rpow_neg hl.le, Real.rpow_two]; field_simp
    rw [hQ]; linarith
  have hQ0 : 0 ≤ Q := by positivity
  have e0 : Real.log lam = -l := by rw [hldef, one_div, Real.log_inv, neg_neg]
  have e1 : lam = Real.exp (-l) := by rw [← e0, Real.exp_log hl]
  -- the potential of the stars
  have h1 := bigM_exp_le k hρ0.le hρ1 (by linarith : 1 ≤ l) hQ0 hQ1
  have h2 : (8 * lam) ^ ⌈η * l⌉₊ ≤ Real.exp (-(η * l ^ 2 / 2)) := by
    have h3 : 8 * lam ≤ Real.exp (-(l / 2)) := by
      have h8 : (8 : ℝ) ≤ Real.exp 3 := by
        have := exp_nat_ge 3
        norm_num at this ⊢
        linarith
      calc 8 * lam ≤ Real.exp 3 * Real.exp (-l) := by rw [← e1]; gcongr
        _ = Real.exp (3 + -l) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    calc _ ≤ Real.exp (-(l / 2)) ^ ⌈η * l⌉₊ := pow_le_pow_left₀ (by positivity) h3 _
      _ = Real.exp (⌈η * l⌉₊ * -(l / 2)) := by rw [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [Nat.le_ceil (η * l)])
  have h3 : W ^ n ≤ Real.exp (Real.log W * ((k + 1 : ℕ) : ℝ) * (η * l + 1)) :=
    pow_ceil_le hW hη.le hl0.le hn
  have hM0 : 0 ≤ bigM k Q 1 + 2 * k + 3 := by
    have := bigM_nonneg (k := k) hQ0 zero_le_one
    positivity
  calc _ ≤ Real.exp (16 * k * ρ * l ^ 2 + 4 * k + (2 * k + 4) + (k + 1) * (l + 4)) *
        (Real.exp (-(η * l ^ 2 / 2)) *
          Real.exp (Real.log W * ((k + 1 : ℕ) : ℝ) * (η * l + 1))) := by gcongr
    _ = Real.exp (16 * k * ρ * l ^ 2 + 4 * k + (2 * k + 4) + (k + 1) * (l + 4) +
        (-(η * l ^ 2 / 2) + Real.log W * ((k + 1 : ℕ) : ℝ) * (η * l + 1))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-C * l) := by
        refine Real.exp_le_exp.2 ?_
        push_cast
        rw [div_le_iff₀ hη] at hLE
        exact III_arith hk0 hlW (by linarith) hρk hE hLE
    _ = lam ^ C := by rw [hldef, exp_mul_log hl, neg_neg]

private lemma Nst_mono (ch : Tr → Finset ℕ) (s0 : ℕ) : ∀ (n : ℕ) (t : Tr),
    Nst ch s0 n t ≤ Nst ch s0 (n + 1) t := by
  intro n
  induction n with
  | zero => intro t; exact (Nst_nonneg ch s0 1 t)
  | succ n ih =>
    intro t
    rw [Nst, Nst]
    exact add_le_add_right (Finset.sum_le_sum fun i _ => ih _) _

private lemma measurable_subAt (v : List ℕ) : Measurable (subAt v) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- The tail beyond the scale of the stars. -/
private lemma star_tail {α c2 lam : ℝ} (hα : 0 < α) (hc2 : 0 < c2)
    (h : ∀ k : ℕ, 1 ≤ k → ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) (hl : 0 < lam) :
    32 * lam ^ 2 * (⌊lam ^ (-2 : ℝ) / 32⌋₊ : ℝ) ≤ 1 ∧
      ν (Set.Ioi ⌊lam ^ (-2 : ℝ) / 32⌋₊) ≤ ENNReal.ofReal (c2 * 32 ^ α * lam ^ (2 * α)) := by
  have hx0 : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hl _
  constructor
  · calc _ ≤ 32 * lam ^ 2 * (lam ^ (-2 : ℝ) / 32) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
      _ = 1 := by rw [Real.rpow_neg hl.le, Real.rpow_two]; field_simp
  · refine (Ioi_le hα hc2 h (by positivity) (Nat.lt_floor_add_one _).le).trans (le_of_eq ?_)
    congr 1
    rw [div_eq_mul_inv, Real.mul_rpow hx0.le (by norm_num), Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 32), inv_inv, ← Real.rpow_mul hl.le,
      show -2 * -α = 2 * α by ring]
    ring

private lemma card_chU_le {T : ℕ} (t : Tr) : (chU T t).card ≤ T := by
  rw [card_chU]; split_ifs with h
  · exact h
  · exact Nat.zero_le _

/-- The integral of the bound for trees with few stars. -/
private lemma III_int {T k K N n s0 : ℕ} {lam m W : ℝ} (hl : 0 < lam) (hm0 : 0 ≤ m) (hmW : m ≤ W)
    (hm : mn ν ≤ ENNReal.ofReal m) {G : Set Tr} (hl16 : lam ≤ 1 / 16)
    (hs0 : 32 * lam ^ 2 * s0 ≤ 1) (hk : lam * (3 * k + 2) ≤ 1) (hNn : N ≤ n)
    (hG : ∀ t ∈ G, (∀ v, IsV (chU T) t v → v.length < n → (chU T (subAt v t)).card ≤ K) ∧
      Nst (chU T) s0 n t ≤ k ∧ ∀ v, IsV (chU T) t v → n < v.length + N → v.length < n →
        ¬ isStar (chU T) s0 (subAt v t)) :
    ∫⁻ t, G.indicator (hitP (chU T) lam n) t ∂(treeLaw ν) ≤ ENNReal.ofReal
      ((bigM k (8 * lam ^ 2 * K + 1) 1 + 2 * k + 3) * ((8 * lam) ^ N * W ^ n)) := by
  set M := bigM k (8 * lam ^ 2 * K + 1) 1 + 2 * k + 3 with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ bigM k (8 * lam ^ 2 * K + 1) 1 := bigM_nonneg (by positivity) zero_le_one
    rw [hM]; positivity
  have h1 : ∀ t, G.indicator (hitP (chU T) lam n) t ≤
      ENNReal.ofReal (M * (8 * lam) ^ N) * ENNReal.ofReal (Zn (chU T) n t) := by
    intro t
    by_cases ht : t ∈ G
    · obtain ⟨h2, h3, h4⟩ := hG t ht
      rw [Set.indicator_of_mem ht, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact hitP_le_III hl rfl (by linarith) hs0 hk rfl hNn h2 h3 h4
    · rw [Set.indicator_of_notMem ht]; exact bot_le
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc M,
    ENNReal.ofReal_mul (p := M * (8 * lam) ^ N) (by positivity)]
  gcongr
  refine (Zn_int_le T n).trans ((pow_le_pow_left' hm n).trans ?_)
  rw [← ENNReal.ofReal_pow hm0]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hm0 hmW n)

/-- Survival is unlikely when no vertex has too many children. -/
private lemma regime_fewA (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {α c2 : ℝ} (hα : 1 < α) (hc2 : 0 < c2)
    (h : ∀ k : ℕ, 1 ≤ k → ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) {C : ℝ} (hC : 0 < C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ T : ℕ, 1 ≤ T →
      (T : ℝ) ≤ ρ * (lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ 2) → ∀ imm : Bool,
        survProb P ξ arrT recT T imm lam ≤ lam ^ C := by
  classical
  obtain ⟨m, hm0, hm⟩ := exists_mn_le hα hc2 h
  set W : ℝ := 2 * m + 1 with hW
  have hW1 : 1 ≤ W := by rw [hW]; linarith
  have hlW : 0 ≤ Real.log W := Real.log_nonneg hW1
  set σ : ℝ := α - 1 with hσ
  have hσ0 : 0 < σ := by rw [hσ]; linarith
  set k : ℕ := ⌈(C + 1) / σ⌉₊ with hk
  have hkσ : C + 1 ≤ σ * k := by
    have := Nat.le_ceil ((C + 1) / σ)
    rw [div_le_iff₀ hσ0] at this; linarith
  set η : ℝ := σ / (2 * (k + 1) * (Real.log W + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηW : Real.log W * ((k + 1 : ℕ) : ℝ) * η ≤ σ / 2 := by
    have e : Real.log W * ((k + 1 : ℕ) : ℝ) * η = σ / 2 * (Real.log W / (Real.log W + 1)) := by
      rw [hη]; push_cast; field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨ρ, hρ0, hρ1, hev⟩ := III_small k hη0 hW1 (C + 1)
  set D : ℝ := 3 * (c2 * 32 ^ α) * Real.exp (Real.log W * ((k + 1 : ℕ) : ℝ)) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨ρ, hρ0, ?_⟩
  filter_upwards [ev_pos, ev_log_ge 1, hev, ev_le (show (0 : ℝ) < 1 / 16 by norm_num),
    ev_le (show (0 : ℝ) < 1 / (3 * k + 2) by positivity),
    ev_le (show (0 : ℝ) < 1 / (k + 3) by positivity),
    ev_rpow_log (show 0 < σ / 2 by positivity) 2 (show 0 < 1 / D by positivity)]
    with lam hl hL1 h1 hl16 hlk hlk3 h2 T hT1 hT imm
  set l := Real.log (1 / lam) with hldef
  have hl0 : 0 < l := by linarith
  set N : ℕ := ⌈η * l⌉₊ with hN
  have hN0 : 0 < N := Nat.ceil_pos.2 (by positivity)
  obtain ⟨hs0, hsν⟩ := star_tail (ν := ν) (lam := lam) (by linarith) hc2 h hl
  set s0 : ℕ := ⌊lam ^ (-2 : ℝ) / 32⌋₊ with hs0d
  set p : ℝ := c2 * 32 ^ α * lam ^ (2 * α) with hp
  have hp0 : 0 ≤ p := by positivity
  set d : ℕ := (k + 1) * N with hd
  have hWd : W ^ d ≤ Real.exp (Real.log W * ((k + 1 : ℕ) : ℝ)) * lam ^ (-(σ / 2)) := by
    refine (pow_ceil_le hW1 hη0.le hl0.le (le_refl ((k + 1) * ⌈η * l⌉₊))).trans ?_
    rw [← exp_mul_log hl, ← hldef, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hηW hl0.le
    nlinarith
  have hθ : Real.exp (σ * l) = lam ^ (-σ) := by rw [hldef, exp_mul_log hl]
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hF0 : 0 ≤ 3 * Real.exp (σ * l) * p * (2 * m + 1) ^ d := by positivity
  have hF : T * (3 * Real.exp (σ * l) * p * (2 * m + 1) ^ d) ≤ 1 := by
    have h3 : (T : ℝ) ≤ lam ^ (-2 : ℝ) * l ^ 2 :=
      hT.trans (mul_le_of_le_one_left (by positivity) hρ1)
    rw [le_div_iff₀ hD0, Real.rpow_two] at h2
    calc _ ≤ lam ^ (-2 : ℝ) * l ^ 2 * (3 * lam ^ (-σ) * p *
          (Real.exp (Real.log W * ((k + 1 : ℕ) : ℝ)) * lam ^ (-(σ / 2)))) := by
          rw [hθ]; gcongr
      _ = (lam ^ (-2 : ℝ) * lam ^ (-σ) * lam ^ (2 * α) * lam ^ (-(σ / 2))) * l ^ 2 * D := by
          rw [hp, hD]; ring
      _ = lam ^ (σ / 2) * l ^ 2 * D := by
          rw [← Real.rpow_add hl, ← Real.rpow_add hl, ← Real.rpow_add hl]
          congr 3; rw [hσ]; ring
      _ ≤ 1 := h2
  have hF' : 3 * Real.exp (σ * l) * p * (2 * m + 1) ^ d ≤ 1 :=
    (le_mul_of_one_le_left hF0 hT1').trans hF
  have htail := Nst_tail (ν := ν) (T := T) (s0 := s0) (θ := σ * l) hp0 hm0 (by positivity) hsν hm
    d k
    hF hF'
  -- the depths and the good events
  set G : ℕ → Set Tr := fun j => {t | Nst (chU T) s0 d t ≤ k} ∩
    ⋂ v : List ℕ, {t | IsV (chU T) t v → (j + 1) * N < v.length + N → v.length < (j + 1) * N →
      ¬ isStar (chU T) s0 (subAt v t)} with hG
  have hGm : ∀ j, MeasurableSet (G j) := by
    intro j
    refine (measurableSet_le (measurable_Nst T s0 d) measurable_const).inter
      (MeasurableSet.iInter fun v => ?_)
    have h3 : {t | IsV (chU T) t v → (j + 1) * N < v.length + N → v.length < (j + 1) * N →
        ¬ isStar (chU T) s0 (subAt v t)} = {t | IsV (chU T) t v}ᶜ ∪
          ({_t | ¬ ((j + 1) * N < v.length + N ∧ v.length < (j + 1) * N)} ∪
            (subAt v ⁻¹' {t | isStar (chU T) s0 t})ᶜ) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage]
      tauto
    rw [h3]
    exact (measurableSet_IsV (measurableSet_chU T) v).compl.union ((MeasurableSet.const _).union
      (measurable_subAt v (measurableSet_isStar T s0)).compl)
  have hcov := surv_le_cover hZ hl T imm (Finset.range (k + 1)) (n := fun j => (j + 1) * N)
    (fun j _ => by positivity) hGm
    (measurableSet_lt measurable_const (measurable_Nst T s0 d) : MeasurableSet
      {t | (k : ℝ) < Nst (chU T) s0 d t}) (by
    intro t
    by_cases h3 : (k : ℝ) < Nst (chU T) s0 d t
    · exact Or.inl h3
    refine Or.inr ?_
    by_contra hcon
    push Not at hcon
    have h4 : ∀ j ∈ Finset.range (k + 1), ∃ v, IsV (chU T) t v ∧ (j + 1) * N < v.length + N ∧
        v.length < (j + 1) * N ∧ isStar (chU T) s0 (subAt v t) := by
      intro j hj
      have h5 := hcon j hj
      by_contra h6
      push Not at h6
      exact h5 ⟨not_lt.1 h3, Set.mem_iInter.2 fun v => h6 v⟩
    choose! v hv1 hv2 hv3 hv4 using h4
    have hinj : Set.InjOn v (Finset.range (k + 1) : Set ℕ) := by
      intro i hi j hj hij
      have a1 := hv2 i hi
      have a2 := hv3 i hi
      have a3 := hv2 j hj
      have a4 := hv3 j hj
      rw [hij] at a1 a2
      rcases lt_trichotomy i j with h7 | h7 | h7
      · have : (i + 1) * N ≤ j * N := Nat.mul_le_mul_right N h7
        rw [Nat.add_mul, one_mul] at a3; omega
      · exact h7
      · have : (j + 1) * N ≤ i * N := Nat.mul_le_mul_right N h7
        rw [Nat.add_mul, one_mul] at a1; omega
    have h8 := card_star_le (ch := chU T) (s0 := s0) (n := d) (t := t)
      (B := (Finset.range (k + 1)).image v) (by
        intro w hw
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
        refine ⟨(hv3 j hj).trans_le (Nat.mul_le_mul_right N ?_), hv1 j hj, hv4 j hj⟩
        have := Finset.mem_range.1 hj; omega)
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h8
    push_cast at h8
    linarith [not_lt.1 h3])
  refine survProb_le (by positivity) (hcov.trans ?_)
  have hint : ∀ j ∈ Finset.range (k + 1),
      ∫⁻ t, (G j).indicator (hitP (chU T) lam ((j + 1) * N)) t ∂(treeLaw ν) ≤
        ENNReal.ofReal (lam ^ (C + 1)) := by
    intro j hj
    have hj' : (j + 1) * N ≤ (k + 1) * N :=
      Nat.mul_le_mul_right N (by have := Finset.mem_range.1 hj; omega)
    refine (III_int (ν := ν) (G := G j) (T := T) (k := k) (K := T) (N := N) (s0 := s0) (W := W)
      hl hm0
      (by rw [hW]; linarith) hm hl16 hs0 ?_ (Nat.le_mul_of_pos_left N (Nat.succ_pos j))
      fun t ht => ⟨fun v _ _ => card_chU_le _, ?_, fun v => Set.mem_iInter.1 ht.2 v⟩).trans
        (ENNReal.ofReal_le_ofReal (h1 T hT _ hj'))
    · rw [le_div_iff₀ (by positivity)] at hlk; exact hlk
    · exact (monotone_nat_of_le_succ (fun n => Nst_mono (chU T) s0 n t) hj').trans ht.1
  calc _ ≤ ENNReal.ofReal (2 * Real.exp (-(σ * l * k))) +
        ∑ _j ∈ Finset.range (k + 1), ENNReal.ofReal (lam ^ (C + 1)) :=
        add_le_add htail (Finset.sum_le_sum hint)
    _ = ENNReal.ofReal (2 * Real.exp (-(σ * l * k)) + (k + 1) * lam ^ (C + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := (k : ℝ) + 1) (by positivity)]
        congr 2
        rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h9 : Real.exp (-(σ * l * k)) ≤ lam ^ (C + 1) := by
          rw [show -(σ * l * k) = -(σ * k) * l by ring, hldef, exp_mul_log hl, neg_neg]
          exact Real.rpow_le_rpow_of_exponent_ge hl (by linarith) hkσ
        have h10 : 0 ≤ lam ^ C := Real.rpow_nonneg hl.le _
        have h11 : lam ^ (C + 1) = lam ^ C * lam := by rw [Real.rpow_add hl, Real.rpow_one]
        rw [le_div_iff₀ (by positivity)] at hlk3
        calc _ ≤ (k + 3) * lam ^ (C + 1) := by linarith
          _ = lam ^ C * (lam * (k + 3)) := by rw [h11]; ring
          _ ≤ lam ^ C * 1 := mul_le_mul_of_nonneg_left hlk3 h10
          _ = _ := mul_one _

end RegimeC

/-! ### Tails with exponent above one: the upper bound for all thresholds -/

section RegimeCup

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ν : Measure ℕ} [IsProbabilityMeasure ν] {ξ : List ℕ → Ω → ℕ}
  {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ}

/-- The trees whose root is a star with at most `K` children, one of which has a star below. -/
private def twoS (T s0 K n : ℕ) : Set Tr :=
  {t | (s0 < t [] ∧ t [] ≤ K) ∧ ∃ i ∈ chU T t, 0 < Nst (chU T) s0 n (sub i t)}

private lemma measurableSet_twoS (T s0 K n : ℕ) : MeasurableSet (twoS T s0 K n) := by
  have h : twoS T s0 K n = {t : Tr | s0 < t [] ∧ t [] ≤ K} ∩
      ⋃ i : ℕ, ({t | i ∈ chU T t} ∩ sub i ⁻¹' {t | 0 < Nst (chU T) s0 n t}) := by
    ext t
    simp only [twoS, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage]
  rw [h]
  exact ((measurable_root measurableSet_Ioi).inter (measurable_root measurableSet_Iic)).inter
    (MeasurableSet.iUnion fun i => (measurableSet_chU T i).inter
      (measurable_sub i (measurableSet_lt measurable_const (measurable_Nst T s0 n))))

private lemma one_le_Nst {ch : Tr → Finset ℕ} {s0 : ℕ} : ∀ (n : ℕ) (t : Tr),
    0 < Nst ch s0 n t → 1 ≤ Nst ch s0 n t := by
  classical
  intro n
  induction n with
  | zero => intro t h; simp [Nst] at h
  | succ n ih =>
    intro t h
    have h0 : 0 ≤ ∑ i ∈ ch t, Nst ch s0 n (sub i t) :=
      Finset.sum_nonneg fun i _ => Nst_nonneg ch s0 n _
    rw [Nst] at h ⊢
    by_cases hs : isStar ch s0 t
    · rw [ite_eq_left hs]; linarith
    · rw [ite_eq_right hs, zero_add] at h ⊢
      obtain ⟨i, hi, hi0⟩ : ∃ i ∈ ch t, 0 < Nst ch s0 n (sub i t) := by
        by_contra hcon
        push Not at hcon
        exact absurd h (not_lt.2 (Finset.sum_nonpos hcon))
      exact (ih _ hi0).trans
        (Finset.single_le_sum (f := fun i => Nst ch s0 n (sub i t))
          (fun i _ => Nst_nonneg ch s0 n _) hi)

/-- A second star close to a star at the root is unlikely. -/
private lemma twoS_le (T s0 K n : ℕ) : treeLaw ν (twoS T s0 K n) ≤
    K * ν (Set.Ioi s0) * (ν (Set.Ioi s0) * (mn ν + 1) ^ n) := by
  have h1 : treeLaw ν (twoS T s0 K n) = ∫⁻ t, (twoS T s0 K n).indicator 1 t ∂(treeLaw ν) :=
    (lintegral_indicator_one (measurableSet_twoS T s0 K n)).symm
  have hm : Measurable fun t => ENNReal.ofReal (Nst (chU T) s0 n t) :=
    (measurable_Nst T s0 n).ennreal_ofReal
  rw [h1]
  calc _ ≤ ∫⁻ t, (if s0 < t [] ∧ t [] ≤ K then ∑ i ∈ Finset.range (t []),
        ENNReal.ofReal (Nst (chU T) s0 n (sub i t)) else 0) ∂(treeLaw ν) := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ twoS T s0 K n
        · obtain ⟨h2, i, hi, hi0⟩ := ht
          rw [Set.indicator_of_mem (show t ∈ twoS T s0 K n from ⟨h2, i, hi, hi0⟩), ite_eq_left h2]
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun i => ENNReal.ofReal (Nst (chU T) s0 n (sub i t))) (fun i _ => bot_le)
            (Finset.mem_range.2 (mem_chU.1 hi).2))
          rw [Pi.one_apply, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (one_le_Nst n _ hi0)
        · rw [Set.indicator_of_notMem ht]; exact bot_le
    _ = (∫⁻ k, (if s0 < k ∧ k ≤ K then (k : ℝ≥0∞) else 0) ∂ν) *
        ∫⁻ t, ENNReal.ofReal (Nst (chU T) s0 n t) ∂(treeLaw ν) :=
        lintegral_tree_sum (fun k => s0 < k ∧ k ≤ K) hm
    _ ≤ _ := by
        refine mul_le_mul' ?_ (Nst_int_le T s0 n)
        calc _ ≤ ∫⁻ k, (K : ℝ≥0∞) * (if s0 < k then (1 : ℝ≥0∞) else 0) ∂ν := by
              refine lintegral_mono fun k => ?_
              by_cases h2 : s0 < k ∧ k ≤ K
              · rw [ite_eq_left h2, ite_eq_left h2.1, mul_one]; exact_mod_cast h2.2
              · rw [ite_eq_right h2]; exact bot_le
          _ = _ := by
              rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top K), lintegral_ite_one]; rfl

/-- The survival probability, split by the shape of the tree near the root. -/
private lemma surv_le_C (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {lam m W : ℝ} (hl : 0 < lam) (hm0 : 0 ≤ m) (hmW : m ≤ W)
    (hm : mn ν ≤ ENNReal.ofReal m) (hl16 : lam ≤ 1 / 16) {s0 K N : ℕ}
    (hs0 : 32 * lam ^ 2 * s0 ≤ 1) (hk : lam * (3 * (1 : ℕ) + 2) ≤ 1) (hsK : s0 ≤ K) (hN : 0 < N)
    (hq : 2 * lam * m ≤ 1 / 2) (n T : ℕ) (imm : Bool) :
    P {ω | {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite} ≤
      ν (Set.Ioi K) + K * ν (Set.Ioi s0) * (ν (Set.Ioi s0) * (mn ν + 1) ^ N) +
        (ENNReal.ofReal (2 * lam * m) * (2 * ν (Set.Ioi s0) + 2⁻¹ ^ n) +
          ENNReal.ofReal ((bigM 1 (8 * lam ^ 2 * K + 1) 1 + 2 * (1 : ℕ) + 3) *
            ((8 * lam) ^ N * W ^ N))) := by
  classical
  set G : Bool → Set Tr := fun b => if b then {t | t [] ≤ s0} else
    {t | (s0 < t [] ∧ t [] ≤ K) ∧ ∀ i ∈ chU T t, ¬ 0 < Nst (chU T) s0 N (sub i t)} with hG
  have hGt : G true = {t | t [] ≤ s0} := by simp [hG]
  have hGf : G false = {t | s0 < t [] ∧ t [] ≤ K} \ twoS T s0 K N := by
    ext t
    simp only [hG, twoS, Set.mem_ofPred_eq, Set.mem_sdiff, Bool.false_eq_true, ite_false]
    push Not
    tauto
  have hmid : MeasurableSet {t : Tr | s0 < t [] ∧ t [] ≤ K} :=
    (measurable_root measurableSet_Ioi).inter (measurable_root measurableSet_Iic)
  have hGm : ∀ b, MeasurableSet (G b) := by
    intro b
    cases b
    · rw [hGf]; exact hmid.diff (measurableSet_twoS T s0 K N)
    · rw [hGt]; exact measurable_root measurableSet_Iic
  have hBm : MeasurableSet ({t : Tr | K < t []} ∪ twoS T s0 K N) :=
    (measurable_root measurableSet_Ioi).union (measurableSet_twoS T s0 K N)
  refine (surv_le_cover hZ hl T imm (Finset.univ : Finset Bool)
    (n := fun b => if b then n + 1 else N) (fun b _ => by cases b <;> simp [hN]) hGm hBm
    (fun t => ?_)).trans ?_
  · by_cases h1 : K < t []
    · exact Or.inl (Or.inl h1)
    by_cases h2 : t ∈ twoS T s0 K N
    · exact Or.inl (Or.inr h2)
    by_cases h3 : t [] ≤ s0
    · exact Or.inr ⟨true, Finset.mem_univ _, by rw [hGt]; exact h3⟩
    · exact Or.inr ⟨false, Finset.mem_univ _, by
        rw [hGf]; exact ⟨⟨not_le.1 h3, not_lt.1 h1⟩, h2⟩⟩
  rw [Fintype.sum_bool]
  have hroot : treeLaw ν {t : Tr | K < t []} = ν (Set.Ioi K) := by
    have h1 := lintegral_root (ν := ν) fun k => if K < k then (1 : ℝ≥0∞) else 0
    rw [lintegral_ite_one] at h1
    have h3 : MeasurableSet {t : Tr | K < t []} := measurable_root measurableSet_Ioi
    rw [← lintegral_indicator_one h3]
    refine Eq.trans (lintegral_congr fun t => ?_) h1
    by_cases h2 : K < t []
    · rw [ite_eq_left h2, Set.indicator_of_mem (show t ∈ {t : Tr | K < t []} from h2)]; rfl
    · rw [ite_eq_right h2, Set.indicator_of_notMem (show t ∉ {t : Tr | K < t []} from h2)]
  refine add_le_add ((measure_union_le _ _).trans
    (add_le_add hroot.le (twoS_le T s0 K N))) (add_le_add ?_ ?_)
  · -- the root is not a star
    rw [hGt, ite_eq_left rfl]
    have hc : lam ≤ 2 * lam * (1 - 2 * lam * lam * s0) := by nlinarith
    have hM1 : ENNReal.ofReal (2 * lam) * M1 ν s0 ≤ ENNReal.ofReal (2 * lam * m) := by
      rw [ENNReal.ofReal_mul (p := 2 * lam) (by positivity)]
      refine mul_le_mul_right (le_trans ?_ hm) _
      exact lintegral_mono fun k => by split_ifs <;> simp
    have hM2 : ENNReal.ofReal (2 * lam) * M1 ν s0 ≤ 2⁻¹ := by
      refine hM1.trans ((ENNReal.ofReal_le_ofReal hq).trans (le_of_eq ?_))
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
    calc _ ≤ ∫⁻ t, (if t [] ≤ s0 then ENNReal.ofReal (VI (chU T) s0 (2 * lam) (n + 1) t) else 0)
          ∂(treeLaw ν) := by
          refine lintegral_mono fun t => ?_
          by_cases ht : t [] ≤ s0
          · rw [Set.indicator_of_mem (show t ∈ {t : Tr | t [] ≤ s0} from ht), ite_eq_left ht]
            exact hitP_le_VI hl (by positivity) hc (n + 1) t
          · rw [Set.indicator_of_notMem (show t ∉ {t : Tr | t [] ≤ s0} from ht)]; exact bot_le
      _ ≤ _ := VI_int_root (by positivity)
      _ ≤ ENNReal.ofReal (2 * lam * m) * (2 * ν (Set.Ioc s0 T) + 2⁻¹ ^ n) :=
          mul_le_mul' hM1 (VI_int_le (by positivity) hM2 n)
      _ ≤ _ := by gcongr; exact Set.Ioc_subset_Ioi_self
  · -- the root is the only star
    rw [ite_eq_right (by simp)]
    have hstar : ∀ t ∈ G false, ∀ v, IsV (chU T) t v → 0 < v.length → v.length < N →
        ¬ isStar (chU T) s0 (subAt v t) := by
      intro t ht v hv hv0 hvN hvs
      rw [hGf] at ht
      cases v with
      | nil => simp at hv0
      | cons i v =>
        refine ht.2 ⟨ht.1, i, hv.1, ?_⟩
        have h1 := card_star_le (ch := chU T) (s0 := s0) (n := N) (t := sub i t) (B := {v}) (by
          intro w hw
          rw [Finset.mem_singleton] at hw
          subst hw
          exact ⟨by simp only [List.length_cons] at hvN; omega, hv.2, hvs⟩)
        rw [Finset.card_singleton, Nat.cast_one] at h1
        linarith
    refine III_int (ν := ν) (G := G false) (T := T) (k := 1) (K := K) (N := N) (n := N) (s0 := s0)
      hl hm0 hmW hm hl16 hs0 hk le_rfl fun t ht => ⟨fun v hv hvN => ?_, ?_, fun v hv h1 h2 => ?_⟩
    · rcases Nat.eq_zero_or_pos v.length with h0 | h0
      · rw [List.length_eq_zero_iff.1 h0, subAt_nil, card_chU]
        rw [hGf] at ht
        split_ifs
        · exact ht.1.2
        · exact Nat.zero_le _
      · exact (not_lt.1 (hstar t ht v hv h0 hvN)).trans hsK
    · obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      have h1 : ∑ i ∈ chU T t, Nst (chU T) s0 N' (sub i t) = 0 := by
        refine Finset.sum_eq_zero fun i hi => le_antisymm (not_lt.1 fun h2 => ?_)
          (Nst_nonneg _ _ _ _)
        rw [hGf] at ht
        exact ht.2 ⟨ht.1, i, hi, h2.trans_le (Nst_mono _ _ _ _)⟩
      change Nst (chU T) s0 (N' + 1) t ≤ _
      rw [Nst, h1, add_zero, Nat.cast_one]
      split_ifs <;> norm_num
    · exact hstar t ht v hv (by omega) h2

/-- Terms of a smaller order than the main term. -/
private lemma ev_small {a e : ℝ} (he : 0 < e) (q : ℝ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ q' ≤ q, D * (lam ^ (a + e) * Real.log (1 / lam) ^ q') ≤
      lam ^ a * Real.log (1 / lam) ^ (-(a : ℝ)) := by
  filter_upwards [ev_pos, ev_log_ge 1, ev_rpow_log he (q + a) (show 0 < 1 / D by positivity)]
    with lam hl hL1 h1 q' hq'
  set l := Real.log (1 / lam) with hldef
  have hl0 : 0 < l := by linarith
  rw [le_div_iff₀ hD] at h1
  have h2 : l ^ q' ≤ l ^ (q + a) * l ^ (-a) := by
    rw [← Real.rpow_add hl0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h3 : 0 < lam ^ a := Real.rpow_pos_of_pos hl _
  have h4 : 0 < l ^ (-a) := Real.rpow_pos_of_pos hl0 _
  have h5 : 0 < lam ^ e := Real.rpow_pos_of_pos hl _
  calc D * (lam ^ (a + e) * l ^ q') ≤ D * (lam ^ (a + e) * (l ^ (q + a) * l ^ (-a))) := by gcongr
    _ = lam ^ e * l ^ (q + a) * D * (lam ^ a * l ^ (-a)) := by rw [Real.rpow_add hl]; ring
    _ ≤ 1 * (lam ^ a * l ^ (-a)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := one_mul _

/-- The upper bound for tail exponents above one. -/
private lemma regime_upC (hZ : HasLaw (fun ω => ((fun v => ξ v ω : Tr), clkOf arrT recT ω))
    ((treeLaw ν).prod clkLaw) P) {α c2 : ℝ} (hα : 1 < α) (hc2 : 0 < c2)
    (h : ∀ k : ℕ, 1 ≤ k → ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-α)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ (T : ℕ) (imm : Bool),
      survProb P ξ arrT recT T imm lam ≤ b * (lam ^ (2 * α) * Real.log (1 / lam) ^ (-(2 * α))) := by
  obtain ⟨m, hm0, hm⟩ := exists_mn_le hα hc2 h
  set W : ℝ := m + 1 with hW
  have hW1 : 1 ≤ W := by rw [hW]; linarith
  have hlW : 0 ≤ Real.log W := Real.log_nonneg hW1
  set σ : ℝ := α - 1 with hσ
  have hσ0 : 0 < σ := by rw [hσ]; linarith
  set η : ℝ := σ / (Real.log W + 1) with hη
  have hη0 : 0 < η := by positivity
  have hηW : Real.log W * η ≤ σ := by
    have e : Real.log W * η = σ * (Real.log W / (Real.log W + 1)) := by rw [hη]; field_simp
    rw [e]
    exact mul_le_of_le_one_right hσ0.le ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨ρ, hρ0, hρ1, hev⟩ := III_small 1 hη0 hW1 (2 * α + 1)
  set c3 : ℝ := c2 * 32 ^ α with hc3
  have hc30 : 0 < c3 := by positivity
  set D1 : ℝ := c3 * c3 * Real.exp (Real.log W) with hD1
  set D2 : ℝ := 2 * m * (2 * c3 + 1) + 1 with hD2
  refine ⟨c2 * ρ ^ (-α) + 2, by positivity, ?_⟩
  filter_upwards [ev_pos, ev_log_ge 1, hev, ev_le (show (0 : ℝ) < 1 / 16 by norm_num),
    ev_le (show (0 : ℝ) < 1 / (4 * (m + 1)) by positivity),
    ev_log_ge (1 / ρ), ev_small (a := 2 * α) hσ0 2 (show 0 < D1 by positivity),
    ev_small (a := 2 * α) one_pos 0 (show 0 < D2 by positivity)]
    with lam hl hL1 h1 hl16 hlm hLρ g1 g2 T imm
  set l := Real.log (1 / lam) with hldef
  have hl0 : 0 < l := by linarith
  have hlam2 : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hl _
  set N : ℕ := ⌈η * l⌉₊ with hN
  have hN0 : 0 < N := Nat.ceil_pos.2 (by positivity)
  obtain ⟨hs0, hsν⟩ := star_tail (ν := ν) (lam := lam) (by linarith) hc2 h hl
  set s0 : ℕ := ⌊lam ^ (-2 : ℝ) / 32⌋₊ with hs0d
  set p : ℝ := c3 * lam ^ (2 * α) with hp
  have hp0 : 0 ≤ p := by positivity
  set x : ℝ := ρ * (lam ^ (-2 : ℝ) * l ^ 2) with hx
  have hx0 : 0 < x := by positivity
  have hρl : 1 ≤ ρ * l ^ 2 := by
    rw [div_le_iff₀ hρ0] at hLρ
    nlinarith
  have hsx : lam ^ (-2 : ℝ) / 32 ≤ x := by
    calc lam ^ (-2 : ℝ) / 32 ≤ lam ^ (-2 : ℝ) * 1 := by linarith
      _ ≤ lam ^ (-2 : ℝ) * (ρ * l ^ 2) := mul_le_mul_of_nonneg_left hρl hlam2.le
      _ = x := by rw [hx]; ring
  set K : ℕ := ⌊x⌋₊ with hK
  have hsK : s0 ≤ K := Nat.floor_le_floor hsx
  have hKx : (K : ℝ) ≤ x := Nat.floor_le hx0.le
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < lam ^ (2 * α) by positivity)
    (show (2⁻¹ : ℝ) < 1 by norm_num)
  rw [le_div_iff₀ (by positivity)] at hlm
  have hlm0 : 0 ≤ lam * m := by positivity
  have hmain := surv_le_C hZ hl hm0 (show m ≤ W by rw [hW]; linarith) hm hl16 (N := N) hs0
    (by push_cast; linarith) hsK hN0 (by linarith) n T imm
  -- the four terms
  have t1 : ν (Set.Ioi K) ≤ ENNReal.ofReal (c2 * ρ ^ (-α) * (lam ^ (2 * α) * l ^ (-(2 * α)))) := by
    refine (Ioi_le (by linarith) hc2 h hx0 (Nat.lt_floor_add_one _).le).trans (le_of_eq ?_)
    rw [hx, Real.mul_rpow hρ0.le (by positivity),
      Real.mul_rpow (x := lam ^ (-2 : ℝ)) (y := l ^ 2) (by positivity) (by positivity),
      ← Real.rpow_mul hl.le, ← Real.rpow_two, ← Real.rpow_mul hl0.le,
      show -2 * -α = 2 * α by ring, show 2 * -α = -(2 * α) by ring, mul_assoc]
  have t2 : K * ν (Set.Ioi s0) * (ν (Set.Ioi s0) * (mn ν + 1) ^ N) ≤
      ENNReal.ofReal (lam ^ (2 * α) * l ^ (-(2 * α))) := by
    have hWN : W ^ N ≤ Real.exp (Real.log W) * lam ^ (-σ) := by
      refine (pow_ceil_le hW1 hη0.le hl0.le (le_of_eq (one_mul ⌈η * l⌉₊).symm)).trans ?_
      rw [← exp_mul_log hl, ← hldef, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hηW hl0.le
      push_cast
      linarith
    have hmW : mn ν + 1 ≤ ENNReal.ofReal W := by
      rw [hW, ENNReal.ofReal_add hm0 zero_le_one, ENNReal.ofReal_one]; gcongr
    have hKx' : (K : ℝ≥0∞) ≤ ENNReal.ofReal (lam ^ (-2 : ℝ) * l ^ 2) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal
        (hKx.trans (mul_le_of_le_one_left (by positivity) hρ1))
    have g1' := g1 2 le_rfl
    calc _ ≤ ENNReal.ofReal (lam ^ (-2 : ℝ) * l ^ 2) * ENNReal.ofReal p *
          (ENNReal.ofReal p * ENNReal.ofReal W ^ N) := by gcongr
      _ = ENNReal.ofReal (lam ^ (-2 : ℝ) * l ^ 2 * p * (p * W ^ N)) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ g1')
          calc _ ≤ lam ^ (-2 : ℝ) * l ^ 2 * p * (p * (Real.exp (Real.log W) * lam ^ (-σ))) := by
                gcongr
            _ = D1 * ((lam ^ (-2 : ℝ) * lam ^ (2 * α) * lam ^ (2 * α) * lam ^ (-σ)) * l ^ 2) := by
                rw [hp, hD1]; ring
            _ = _ := by
                rw [← Real.rpow_add hl, ← Real.rpow_add hl, ← Real.rpow_add hl, Real.rpow_two,
                  show -2 + 2 * α + 2 * α + -σ = 2 * α + σ by rw [hσ]; ring]
  have t34 : ENNReal.ofReal (2 * lam * m) * (2 * ν (Set.Ioi s0) + 2⁻¹ ^ n) +
      ENNReal.ofReal ((bigM 1 (8 * lam ^ 2 * K + 1) 1 + 2 * (1 : ℕ) + 3) *
        ((8 * lam) ^ N * W ^ N)) ≤ ENNReal.ofReal (lam ^ (2 * α) * l ^ (-(2 * α))) := by
    have h3 := h1 K hKx N (Nat.le_mul_of_pos_left N (Nat.succ_pos 1))
    have h2n : (2⁻¹ : ℝ≥0∞) ^ n ≤ ENNReal.ofReal (lam ^ (2 * α)) := by
      have e : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
      rw [e, ← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hn.le
    have g2' := g2 0 le_rfl
    rw [Real.rpow_zero, mul_one] at g2'
    calc _ ≤ ENNReal.ofReal (2 * lam * m) *
            (ENNReal.ofReal 2 * ENNReal.ofReal p + ENNReal.ofReal (lam ^ (2 * α))) +
          ENNReal.ofReal (lam ^ (2 * α + 1)) := by
          refine add_le_add (mul_le_mul_right (add_le_add (mul_le_mul' (by simp) hsν) h2n) _)
            (ENNReal.ofReal_le_ofReal h3)
      _ = ENNReal.ofReal (2 * lam * m * (2 * p + lam ^ (2 * α)) + lam ^ (2 * α + 1)) := by
          rw [← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) g2')
          rw [hp, hD2, Real.rpow_add hl, Real.rpow_one]; ring
  refine survProb_le (by positivity) (hmain.trans ((add_le_add (add_le_add t1 t2) t34).trans
    (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end RegimeCup

/-! ### The main theorem -/

/-- **Targeted immunisation thresholds for the contact process on power-law trees.**
The offspring law is supercritical with tail `P(X ≥ k) ~ cstar * k^(2-τ)`,
where `τ > 2` and `cstar > 0`. The offspring counts, rate-one exponential
arrow inter-arrivals and recovery inter-arrivals are jointly independent.
The contact process starts with only the root infected, recovers at rate one,
and infects each healthy neighbour at rate `lam`.

For `T(lam) → ∞` as `lam → 0⁺`, the conclusions hold for both truncation
(`imm = false`) and targeted immunisation (`imm = true`):
* For `τ < 2.5`, extinction occurs below any constant `ρ₁ < rhoCrit τ cstar`
  times `lam^(-1/(3-τ))`.
* For `τ ≤ 2.5`, above any constant `ρ₂ > rhoCrit τ cstar` times that scale,
  survival is bounded above and below by positive multiples of
  `lam^((τ-2)/(3-τ))`. This includes the endpoint refinement of Proposition 4.1.
* For `τ = 2.5`, fixed positive threshold constants give extinction below
  `ρ₁ * lam^(-2)` and survival of order `lam` above `ρ₂ * lam^(-2)`.
* For `2.5 < τ ≤ 3` and every `δ > 0`, survival is
  `O(exp(-lam^(-2+δ)))` below `ρ₁ * lam^(-2) * log(1/lam)`, and of order
  `lam^(2*τ-4) / log(1/lam)^(τ-2)` above `ρ₂` times the same scale.
* For `τ > 3` and every `C > 0`, survival is `O(lam^C)` below
  `ρ₁ * lam^(-2) * log(1/lam)^2`, and of order
  `lam^(2*τ-4) / log(1/lam)^(2*τ-4)` above `ρ₂` times the same scale.

All threshold and positive comparison constants are chosen before `T` and `imm`.
The estimates are eventual pointwise implications: each qualifying small positive
`lam` satisfies its bound even when `T` oscillates across the threshold.
The neighbourhood witnessing eventuality may depend on `T`.

Source: J. Fernley and E. Jacob, "Targeted immunization thresholds for the contact
process on power-law trees", Stochastic Processes and their Applications 176 (2024),
104425, https://doi.org/10.1016/j.spa.2024.104425; numbering as in arXiv:2312.04438:
Section 1, main theorem and the claim on immunisation versus truncation;
Proposition 4.1. -/
public theorem targetedImmunisation_threshold
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (ξ : List ℕ → Ω → ℕ)
    (arrT : EdgeIdx → ℕ → Ω → ℝ) (recT : List ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ v : List ℕ, HasLaw (ξ v) ν P)
    (harr : ∀ (e : EdgeIdx) (n : ℕ), HasLaw (arrT e n) (expMeasure 1) P)
    (hrec : ∀ (v : List ℕ) (n : ℕ), HasLaw (recT v n) (expMeasure 1) P)
    (hind : iIndepFun (β := fun _ : List ℕ ⊕ (EdgeIdx × ℕ) ⊕ (List ℕ × ℕ) => ℝ)
      (fun j ω => match j with
        | .inl v => (ξ v ω : ℝ)
        | .inr (.inl (e, n)) => arrT e n ω
        | .inr (.inr (v, n)) => recT v n ω) P)
    (τ cstar : ℝ) (hτ : 2 < τ) (hc : 0 < cstar)
    (htail : Tendsto (fun k : ℕ => ν.real (Set.Ici k) / (cstar * (k : ℝ) ^ (2 - τ)))
      atTop (𝓝 1))
    (hsuper : 1 < MathlibExt.Probability.GaltonWatson.mean ν) :
    (τ < 2.5 → ∀ ρ₁ : ℝ, ρ₁ < rhoCrit τ cstar →
      ∀ (T : ℝ → ℕ), Tendsto T (𝓝[>] (0 : ℝ)) atTop → ∀ imm : Bool,
      ∀ᶠ lam in 𝓝[>] (0 : ℝ), (T lam : ℝ) ≤ ρ₁ * lam ^ (-(1 / (3 - τ))) →
        survProb P ξ arrT recT (T lam) imm lam = 0) ∧
    (τ ≤ 2.5 → ∀ ρ₂ : ℝ, rhoCrit τ cstar < ρ₂ →
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        ∀ (T : ℝ → ℕ), Tendsto T (𝓝[>] (0 : ℝ)) atTop → ∀ imm : Bool,
        ∀ᶠ lam in 𝓝[>] (0 : ℝ), ρ₂ * lam ^ (-(1 / (3 - τ))) ≤ (T lam : ℝ) →
          a * lam ^ ((τ - 2) / (3 - τ)) ≤ survProb P ξ arrT recT (T lam) imm lam ∧
          survProb P ξ arrT recT (T lam) imm lam ≤ b * lam ^ ((τ - 2) / (3 - τ))) ∧
    (τ = 2.5 → ∃ ρ₁ ρ₂ a b : ℝ,
      0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < a ∧ 0 < b ∧
        ∀ (T : ℝ → ℕ), Tendsto T (𝓝[>] (0 : ℝ)) atTop → ∀ imm : Bool,
        ∀ᶠ lam in 𝓝[>] (0 : ℝ),
          ((T lam : ℝ) ≤ ρ₁ * lam ^ (-2 : ℝ) →
            survProb P ξ arrT recT (T lam) imm lam = 0) ∧
          (ρ₂ * lam ^ (-2 : ℝ) ≤ (T lam : ℝ) →
            a * lam ≤ survProb P ξ arrT recT (T lam) imm lam ∧
            survProb P ξ arrT recT (T lam) imm lam ≤ b * lam)) ∧
    (2.5 < τ → τ ≤ 3 → ∀ δ : ℝ, 0 < δ →
      ∃ ρ₁ ρ₂ K a b : ℝ,
        0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < K ∧ 0 < a ∧ 0 < b ∧
          ∀ (T : ℝ → ℕ), Tendsto T (𝓝[>] (0 : ℝ)) atTop → ∀ imm : Bool,
          ∀ᶠ lam in 𝓝[>] (0 : ℝ),
            ((T lam : ℝ) ≤ ρ₁ * lam ^ (-2 : ℝ) * Real.log (1 / lam) →
              survProb P ξ arrT recT (T lam) imm lam ≤
                K * Real.exp (-(lam ^ (-2 + δ)))) ∧
            (ρ₂ * lam ^ (-2 : ℝ) * Real.log (1 / lam) ≤ (T lam : ℝ) →
              a * (lam ^ (2 * τ - 4) / Real.log (1 / lam) ^ (τ - 2)) ≤
                survProb P ξ arrT recT (T lam) imm lam ∧
              survProb P ξ arrT recT (T lam) imm lam ≤
                b * (lam ^ (2 * τ - 4) / Real.log (1 / lam) ^ (τ - 2)))) ∧
    (3 < τ → ∀ C : ℝ, 0 < C →
      ∃ ρ₁ ρ₂ K a b : ℝ,
        0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < K ∧ 0 < a ∧ 0 < b ∧
          ∀ (T : ℝ → ℕ), Tendsto T (𝓝[>] (0 : ℝ)) atTop → ∀ imm : Bool,
          ∀ᶠ lam in 𝓝[>] (0 : ℝ),
            ((T lam : ℝ) ≤ ρ₁ * lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ (2 : ℝ) →
              survProb P ξ arrT recT (T lam) imm lam ≤ K * lam ^ C) ∧
            (ρ₂ * lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ (2 : ℝ) ≤ (T lam : ℝ) →
              a * (lam ^ (2 * τ - 4) / Real.log (1 / lam) ^ (2 * τ - 4)) ≤
                survProb P ξ arrT recT (T lam) imm lam ∧
              survProb P ξ arrT recT (T lam) imm lam ≤
                b * (lam ^ (2 * τ - 4) / Real.log (1 / lam) ^ (2 * τ - 4))))
    := by
  have hZ := hasLaw_joint hξ harr hrec hind
  have hα : 0 < τ - 2 := by linarith
  have htail' : Tendsto (fun k : ℕ => ν.real (Set.Ici k) / (cstar * (k : ℝ) ^ (-(τ - 2))))
      atTop (𝓝 1) := by simpa only [neg_sub] using htail
  have e1 : 1 - (τ - 2) = 3 - τ := by ring
  have e25 : (2.5 : ℝ) = 5 / 2 := by norm_num
  have hrho : ((1 - (τ - 2)) / ((τ - 2) * cstar)) ^ (1 / (1 - (τ - 2))) = rhoCrit τ cstar := by
    rw [e1]; rfl
  obtain ⟨c1, c2, hc1, hc2, htb⟩ := tail_bounds hα hc htail'
  have hup : ∀ k : ℕ, 1 ≤ k → ν.real (Set.Ici k) ≤ c2 * (k : ℝ) ^ (-(τ - 2)) :=
    fun k hk => (htb k hk).2
  have hm : 1 < ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν := hsuper
  have h2 : τ ≤ 2.5 → ∀ ρ₂ : ℝ, rhoCrit τ cstar < ρ₂ →
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        ∀ (T : ℝ → ℕ), Tendsto T (𝓝[>] (0 : ℝ)) atTop → ∀ imm : Bool,
        ∀ᶠ lam in 𝓝[>] (0 : ℝ), ρ₂ * lam ^ (-(1 / (3 - τ))) ≤ (T lam : ℝ) →
          a * lam ^ ((τ - 2) / (3 - τ)) ≤ survProb P ξ arrT recT (T lam) imm lam ∧
          survProb P ξ arrT recT (T lam) imm lam ≤ b * lam ^ ((τ - 2) / (3 - τ)) := by
    intro hτ2 ρ₂ hρ
    rw [e25] at hτ2
    have hα2 : τ - 2 ≤ 1 / 2 := by linarith
    obtain ⟨b, hb, hub⟩ := regime_upA hZ hα hα2 hc2 hup
    obtain ⟨a, ha, hlb⟩ := regime_lowA hZ hα hα2 hc htail' (by rw [hrho]; exact hρ)
    simp only [e1] at hub hlb
    refine ⟨a, b, ha, hb, fun T _ imm => ?_⟩
    filter_upwards [hlb, ev_pos, ev_le one_pos] with lam h1 h2 h3 h4
    exact ⟨h1 (T lam) imm h4, hub lam h2 h3 (T lam) imm⟩
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · intro hτ2 ρ₁ hρ T hT imm
    rw [e25] at hτ2
    have h3 := regime_ext hZ hα (by linarith) hc htail' (by rw [hrho]; exact hρ) hT imm
    simpa only [e1] using h3
  · intro hτ2
    obtain ⟨ρ₁, hρ₁, hext⟩ := regime_ext_half hZ hc2 (by
      intro k hk
      have h3 := hup k hk
      rwa [show τ - 2 = 1 / 2 by rw [hτ2]; norm_num] at h3)
    have hτ3 : 0 ≤ 3 - τ := by rw [hτ2]; norm_num
    have hr0 : 0 ≤ rhoCrit τ cstar := Real.rpow_nonneg (div_nonneg hτ3 (mul_pos hα hc).le) _
    obtain ⟨a, b, ha, hb, hh⟩ := h2 hτ2.le (rhoCrit τ cstar + 1) (by linarith)
    have e3 : -(1 / (3 - τ)) = -2 := by rw [hτ2]; norm_num
    have e4 : (τ - 2) / (3 - τ) = 1 := by rw [hτ2]; norm_num
    refine ⟨ρ₁, rhoCrit τ cstar + 1, a, b, hρ₁, by linarith, ha, hb, fun T hT imm => ?_⟩
    filter_upwards [hh T hT imm, ev_pos] with lam h3 h4
    rw [e3, e4, Real.rpow_one] at h3
    exact ⟨hext lam h4 (T lam) imm, h3⟩
  · intro hτ2 hτ3 δ hδ
    rw [e25] at hτ2
    have a1 : 1 / 2 < τ - 2 := by linarith
    have a2 : τ - 2 ≤ 1 := by linarith
    set η : ℝ := min (min (1 / 8) ((τ - 2 - 1 / 2) / 4)) (δ / 3) with hη
    have hη0 : 0 < η := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
    have hη1 : η ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : η ≤ (τ - 2 - 1 / 2) / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hη3 : η ≤ δ / 3 := min_le_right _ _
    obtain ⟨ρ₁, hρ₁, -, hext⟩ := regime_VII hZ a1 a2 hc2 hup hη0 hη1 (by linarith)
    obtain ⟨b, hb, hub⟩ := regime_upB hZ a1 a2 hc2 hup
    obtain ⟨ρ₂, a, hρ₂, ha, hlb⟩ := regime_lowB hZ hα a2 hc1 hc2 htb hm
    refine ⟨ρ₁, ρ₂, 1, a, b, hρ₁, hρ₂, one_pos, ha, hb, fun T _ imm => ?_⟩
    filter_upwards [hext, hub, hlb, ev_pos, ev_le one_pos, ev_log_ge 1] with lam k1 k2 k3 hl hl1 hL
    have hL0 : 0 ≤ Real.log (1 / lam) := by linarith
    have e5 : lam ^ (2 * τ - 4) / Real.log (1 / lam) ^ (τ - 2) =
        lam ^ (2 * (τ - 2)) * Real.log (1 / lam) ^ (-(τ - 2)) := by
      rw [Real.rpow_neg hL0, div_eq_mul_inv, show 2 * τ - 4 = 2 * (τ - 2) by ring]
    rw [e5]
    refine ⟨fun h4 => ?_, fun h4 => ⟨?_, k2 _ _⟩⟩
    · refine survProb_le (by positivity) ((k1 (T lam) h4 (T lam) imm).trans ?_)
      rw [Set.Ioc_self, measure_empty, mul_zero, zero_add, one_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
      exact Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith)
    · have h5 := k3 (T lam) imm (by rwa [Real.rpow_one, ← mul_assoc])
      rwa [one_mul] at h5
  · intro hτ2 C hC
    have a1 : 1 < τ - 2 := by linarith
    obtain ⟨ρ₁, hρ₁, hext⟩ := regime_fewA hZ a1 hc2 hup hC
    obtain ⟨b, hb, hub⟩ := regime_upC hZ a1 hc2 hup
    obtain ⟨ρ₂, a, hρ₂, ha, hlb⟩ := regime_lowC hZ a1 hc1 hc2 htb hm
    refine ⟨ρ₁, ρ₂, 1, a, b, hρ₁, hρ₂, one_pos, ha, hb, fun T hT imm => ?_⟩
    filter_upwards [hext, hub, hlb, ev_log_ge 1, hT.eventually_ge_atTop 1] with lam k1 k2 k3 hL hT1
    have hL0 : 0 ≤ Real.log (1 / lam) := by linarith
    have e5 : lam ^ (2 * τ - 4) / Real.log (1 / lam) ^ (2 * τ - 4) =
        lam ^ (2 * (τ - 2)) * Real.log (1 / lam) ^ (-(2 * (τ - 2))) := by
      rw [Real.rpow_neg hL0, div_eq_mul_inv, show 2 * τ - 4 = 2 * (τ - 2) by ring]
    rw [e5]
    refine ⟨fun h4 => ?_, fun h4 => ⟨k3 (T lam) imm (by rwa [← mul_assoc]), k2 _ _⟩⟩
    rw [Real.rpow_two, mul_assoc] at h4
    rw [one_mul]
    exact k1 (T lam) hT1 h4 imm

end WantedExt.Biology.Epidemiology.TargetedImmunisationThresholdWanted
