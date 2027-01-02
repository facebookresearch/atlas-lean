/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.IteratedRandomMap
public import MathlibExt.Probability.MarkovChainChapmanKolmogorov
public import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # The queue seen at departures in an M/G/1 system -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open MathlibExt.Probability.MarkovChainChapmanKolmogorov
open IteratedRandomMap
open scoped ENNReal NNReal

namespace ProbabilityTheory.Queueing

private abbrev step (i a : ℕ) := i - 1 + a
private abbrev queue (initial : ℕ) (n : ℕ) (ω : ℕ → ℕ) := run step initial ω n
private lemma queue_meas (initial n : ℕ) : Measurable (queue initial n) :=
  measurable_run (f := step) .of_discrete initial n

private noncomputable def transition (ν : Measure ℕ) : Kernel ℕ ℕ :=
  ⟨fun i ↦ ν.map (step i), .of_discrete⟩

private instance (ν : Measure ℕ) [IsProbabilityMeasure ν] : IsMarkovKernel (transition ν) :=
  ⟨fun i ↦ (inferInstance : IsProbabilityMeasure (ν.map (step i)))⟩

-- Conditioning on a countable state: on each fiber, only the new independent count is random.
private lemma departure_markov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (A : ℕ → Ω → ℕ) (hmA : ∀ i, Measurable (A i))
    (hindA : iIndepFun A P) (hlaw : ∀ i, HasLaw (A i) ν P) (initial : ℕ) :
    let X := fun n (ω : Ω) ↦ queue initial n (fun i ↦ A i ω)
    let F := Filtration.natural X (fun n ↦ ((queue_meas initial n).comp
      (measurable_pi_iff.mpr hmA)).stronglyMeasurable)
    IsMarkovChain X F (transition ν) P := by
  intro X F
  have : IsProbabilityMeasure P := hindA.isProbabilityMeasure
  let K := transition ν
  let inputs (ω : Ω) (j : ℕ) := A j ω
  have hmX (n : ℕ) : Measurable (X n) := (queue_meas initial n).comp (measurable_pi_iff.mpr hmA)
  have hX := (Filtration.stronglyAdapted_natural (u := X)
    (fun n ↦ (hmX n).stronglyMeasurable)).adapted
  refine ⟨hX, ?_⟩; intro n C hC
  let Z := A n
  let past := Finset.range n
  have hle : F n ≤ (Filtration.piFinset (X := fun _ : ℕ ↦ ℕ) past).comap inputs := by
    rw [show F n = _ from Filtration.natural_eq_comap X _ n, ← measurable_iff_comap_le]
    refine @Measurable.of_eval _ _ _ ((Filtration.piFinset (X := fun _ : ℕ ↦ ℕ) past).comap inputs)
      _ _ ?_
    intro j
    have hm := measurable_piFinset_of_dependsOn (s := past) (queue_meas initial j)
      (fun x y eqs ↦ run_congr step initial j fun i hi ↦ eqs i (Finset.mem_range.mpr
        (lt_of_lt_of_le hi j.property)))
    exact hm.comp (comap_measurable inputs)
  have joint := hindA.indepFun_finset {n} past (Finset.disjoint_singleton_left.mpr
    Finset.notMem_range_self) hmA
  have hind : IndepFun Z (fun (ω : Ω) (j : past) ↦ A j ω) P :=
    joint.comp (measurable_pi_apply (⟨n, by simp⟩ : ({n} : Finset ℕ))) measurable_id
  have hi : Indep (MeasurableSpace.comap Z inferInstance) (F n) P := by
    apply indep_of_indep_of_le_right _ hle
    rw [Filtration.piFinset_eq_comap_restrict, MeasurableSpace.comap_comp]
    exact hind
  let Y : Ω → ℝ := C.indicator (fun _ ↦ (1 : ℝ)) ∘ X (n + 1)
  let g (i : ℕ) := (step i ⁻¹' C).indicator (fun _ ↦ (1 : ℝ))
  have hint : Integrable Y P := by
    change Integrable (((X (n + 1)) ⁻¹' C).indicator (fun _ ↦ (1 : ℝ))) P
    exact (integrable_const _).indicator (hmX _ hC)
  have forState (i : ℕ) : ∀ᵐ ω ∂P, X n ω = i → P[Y | F n] ω = (K i C).toReal := by
    let A := X n ⁻¹' {i}
    have hA : MeasurableSet[F n] A := hX n (measurableSet_singleton i)
    have hg : Integrable (g i ∘ Z) P := by
      change Integrable ((Z ⁻¹' (step i ⁻¹' C)).indicator (fun _ ↦ (1 : ℝ))) P
      exact (integrable_const _).indicator (hmA n .of_discrete)
    have onA : A.indicator Y = A.indicator (g i ∘ Z) := by
      apply indicator_congr; intro ω hω; change X n ω = i at hω
      change C.indicator _ (step (X n ω) (Z ω)) = _
      rw [hω]; exact (indicator_comp_right (step i)).symm
    have hZ : Measurable[MeasurableSpace.comap Z inferInstance] Z := comap_measurable _
    have indep := condExp_indep_eq (hmA n).comap_le (F.le n)
      ((Measurable.of_discrete (f := g i)).comp hZ).stronglyMeasurable hi
    have muZ : HasLaw Z ν P := hlaw n
    have avg : (∫ ω, (g i ∘ Z) ω ∂P) = (K i C).toReal := by
      rw [muZ.integral_comp (f := g i) Measurable.of_discrete.aestronglyMeasurable]
      dsimp only [g]; rw [integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one]
      change _ = (ν.map (step i) C).toReal; rw [Measure.map_apply .of_discrete hC]; rfl
    have hcond := condExp_indicator hint hA
    rw [onA] at hcond
    filter_upwards [hcond, condExp_indicator hg hA, indep] with ω h₁ h₂ h₃
    intro hω; have mem : ω ∈ A := hω
    rw [indicator_of_mem mem] at h₁ h₂; exact h₁.symm.trans (h₂.trans (h₃.trans avg))
  filter_upwards [ae_all_iff.mpr forState] with ω hω; exact hω _ rfl

/-- **The embedded Markov chain of the M/G/1 queue.** Consider a work-conserving FIFO queue
at departure epochs, starting with $i_0$ customers. In the embedded model the counts $A_n$ of
arrivals during successive services are independent. Each has the Poisson law of mean
$\lambda t$ mixed over the service duration $t$ with law $B$ on $[0,\infty)$. Include the
arrival starting the next service when the server is idle. The post-departure counts satisfy
$L_{n+1}=\max(L_n-1,0)+A_n$ and form a homogeneous Markov chain given their full history.
Writing $d=\max(i-1,0)$, the probability of going from $i$ to $j<d$ is zero. For $j\ge d$ it
is the integral against $B$ of the Poisson mass at $j-d$ with mean $\lambda t$.

Source: I. Adan and J. Resing, *Queueing Systems* (2015),
[§7.2, pp. 62–63, departure recursion, transition matrix and (7.2)](https://www.win.tue.nl/~iadan/queueing.pdf#page=62).
The notes give the embedded chain for Poisson arrivals and use a service density in (7.2).
Here the embedded count law is an input; the result allows atoms in $B$ and any fixed initial
count without a stationarity assumption. Adan and Resing assume $\lambda > 0$ so service can
resume from an empty system; the statement
for any arrival rate $\lambda \ge 0$ is proved here. -/
theorem mg1_embedded_departure_chain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (rate : ℝ≥0) (B : Measure ℝ≥0)
    [IsProbabilityMeasure B] (A : ℕ → Ω → ℕ) (hmA : ∀ n, Measurable (A n))
    (hindA : iIndepFun A P) (hlaw : ∀ n, HasLaw (A n) (B.bind fun t ↦ poissonMeasure (rate * t)) P)
    (initial : ℕ) (total : ℕ → Ω → ℕ) (h₀ : ∀ ω, total 0 ω = initial)
    (hstep : ∀ n ω, total (n + 1) ω = total n ω + A n ω + (if total n ω = n then 1 else 0)) :
    let X := fun n ω ↦ total n ω - n
    (∀ n ω, X (n + 1) ω = X n ω - 1 + A n ω) ∧
    ∃ (hm : ∀ n, StronglyMeasurable (X n)) (K : Kernel ℕ ℕ) (_ : IsMarkovKernel K),
      IsMarkovChain X (Filtration.natural X hm) K P ∧
      ∀ i j : ℕ, K i {j} = if i - 1 ≤ j then
        ∫⁻ t, ENNReal.ofReal (Real.exp (-(rate * t : ℝ≥0)) * (rate * t : ℝ≥0) ^ (j - (i - 1)) /
          ((j - (i - 1)).factorial : ℝ)) ∂B else 0 := by
  intro X
  let ν := B.bind fun t ↦ poissonMeasure (rate * t)
  let inputs (ω : Ω) (i : ℕ) := A i ω
  have count (n : ℕ) (ω : Ω) : total n ω = queue initial n (inputs ω) + n := by
    induction n with
    | zero => simpa using h₀ ω
    | succ n ih =>
      rw [hstep, ih]; change _ = queue initial n (inputs ω) - 1 + A n ω + (n + 1)
      split_ifs <;> omega
  have eqX : X = fun n ω ↦ queue initial n (inputs ω) := funext₂ fun n ω ↦ by simp [X, count]
  rw [eqX]
  have hm : Measurable fun t : ℝ≥0 ↦ poissonMeasure (rate * t) :=
    measurable_poissonMeasure.comp (by fun_prop)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_bind hm.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)
  refine ⟨fun _ _ ↦ rfl, fun n ↦ ((queue_meas initial n).comp
    (measurable_pi_iff.mpr hmA)).stronglyMeasurable, transition ν, inferInstance,
    departure_markov P ν A hmA hindA hlaw initial, fun i j ↦ ?_⟩
  change ν.map (step i) {j} = _
  rw [Measure.map_apply .of_discrete (measurableSet_singleton _)]
  split_ifs with h
  · rw [show step i ⁻¹' {j} = {j - (i - 1)} by ext a; change i - 1 + a = j ↔ a = _; omega]
    change B.bind _ _ = _; rw [Measure.bind_apply (measurableSet_singleton _) hm.aemeasurable]
    simp only [poissonMeasure_singleton]
  · have empty : step i ⁻¹' {j} = ∅ := by
      ext a; change i - 1 + a = j ↔ False
      exact ⟨fun he ↦ h (he ▸ Nat.le_add_right _ _), False.elim⟩
    rw [empty, measure_empty]

end ProbabilityTheory.Queueing
