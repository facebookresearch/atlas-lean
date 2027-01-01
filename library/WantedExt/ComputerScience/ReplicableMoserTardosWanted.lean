/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.PACLearning.ReplicableAlgorithms
public import CSLibExt.Algorithms.Lean.Approximation.MoserTardos
public import MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneral
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.OfFn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Replicable Moser–Tardos constraint solving
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Cslib.Algorithms.Lean.MoserTardos
open scoped ENNReal

namespace Cslib.MachineLearning.PACLearning.ReplicableMoserTardos

local instance permutationMeasurableSpace (A : Type*) (L : ℕ) :
    MeasurableSpace (Equiv.Perm (A × Fin L)) := ⊤

local instance permutationMeasurableSingletonClass (A : Type*) (L : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (A × Fin L)) := ⟨fun _ => trivial⟩

local instance optionMeasurableSpace (A : Type*) : MeasurableSpace (Option A) := ⊤

local instance optionMeasurableSingletonClass (A : Type*) :
    MeasurableSingletonClass (Option A) := ⟨fun _ => trivial⟩

/-- One shared enumeration for each variable and resampling-table position. -/
abbrev EnumerationSeed {V : Type*} (α : V → Type*) (L : ℕ) :=
  ResamplingTable (fun v => Equiv.Perm (α v × Fin L))

/-- Independent uniform permutations of the value tokens, including the initial positions. -/
noncomputable def enumerationLaw {V : Type*} (α : V → Type*) [∀ v, Fintype (α v)]
    (L : ℕ) : ProbabilityMeasure (EnumerationSeed α L) := by
  classical
  let law (v : V) : Measure (Equiv.Perm (α v × Fin L)) :=
    Measure.uniformOfFinset Finset.univ
  have hprob (v : V) : IsProbabilityMeasure (law v) := by
    constructor
    dsimp [law]
    rw [Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self, Fintype.card_ne_zero]
  letI := hprob
  let μ := resamplingTableMeasure (X := fun v => Equiv.Perm (α v × Fin L)) law
  haveI : IsProbabilityMeasure μ := by
    unfold μ resamplingTableMeasure
    infer_instance
  exact μ.toProbabilityMeasure

/-- Return the value of the first accepted token in a shared enumeration. A value with
weight `w a` accepts exactly the tokens `(a, k)` with `k < w a`. For weights summing to
the positive denominator, an accepted token exists, so the default is never used. -/
noncomputable def correlatedDraw {A : Type*} [Fintype A] [Nonempty A] {L : ℕ}
    (w : A → ℕ) (order : Equiv.Perm (A × Fin L)) : A := by
  classical
  let tokens := List.ofFn fun k : Fin (Fintype.card (A × Fin L)) =>
    order ((Fintype.equivFin (A × Fin L)).symm k)
  exact ((tokens.find? fun t => decide (t.2.val < w t.1)).map Prod.fst).getD
    (Classical.choice inferInstance)

/-- A bounded resampling run. The selector observes only previous assignments and event
labels, its independent rule seed, and the current assignment. The assignment is checked
after the last permitted resampling, including when the budget is zero. -/
def boundedRun {V ι Θ : Type*} {α : V → Type*} [DecidableEq V]
    (vbl : ι → Finset V)
    (choose : Θ → List (ι × ((v : V) → α v)) → ((v : V) → α v) → Option ι)
    (θ : Θ) (table : (v : V) → ℕ → α v) :
    ℕ → (V → ℕ) → List (ι × ((v : V) → α v)) → Option ((v : V) → α v)
  | 0, count, history =>
    let a := fun v => table v (count v)
    match choose θ history a with
    | none => some a
    | some _ => none
  | B + 1, count, history =>
    let a := fun v => table v (count v)
    match choose θ history a with
    | none => some a
    | some e => boundedRun vbl choose θ table B
        (fun v => if v ∈ vbl e then count v + 1 else count v) (history ++ [(e, a)])

/-- **Replicable constraint solving by Moser–Tardos.** Finite variables have finite,
nonempty discrete value spaces. Measurable learned laws have integer weights with common
positive denominator `L`. Bad events depend on their designated variables, and the graph
contains every variable-overlap edge. A non-anticipating selector picks only occurring
events and stops exactly when none occurs. Each table entry uses an independent uniform
enumeration, shared between datasets; the rule seed is also shared and independent of the
enumerations. The output kernel is the deterministic bounded run, with `none` on timeout.

For good datasets the event probabilities are at most `p`, the degrees are at most `d`,
and `exp 1 * p * (d + 1) ≤ 1`. For every budget, shared-seed disagreement on two iid
datasets drawn independently of the entire shared seed is at most four times the sum of
expected variable-wise total variation distances plus the probability of a bad dataset. For a
dataset and a fresh seed drawn independently of it, failure to return a satisfying assignment
is at most `card ι / ((d + 1) * (B + 1))` plus that same bad-dataset probability.

Sources: R. A. Moser and G. Tardos, *A Constructive Proof of the General Lovász Local
Lemma*, J. ACM 57(2), Article 11 (2010), Algorithm 1.1 and the resampling-table analysis;
T. Holenstein, *Parallel Repetition: Simplifications and the No-Signaling Case*, Theory
of Computing 5 (2009), correlated sampling; R. Impagliazzo, R. Lei, T. Pitassi and
J. Sorrell, *Reproducibility in Learning*, STOC (2022), shared-randomness replicability.
Discrete measurability and nonempty value spaces make the finite sampling model explicit. -/
theorem_wanted replicableMoserTardos
    {X V ι Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (α : V → Type*) [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    [∀ v, MeasurableSpace (α v)] [∀ v, MeasurableSingletonClass (α v)]
    (m L : ℕ) (hL : 0 < L) (D : ProbabilityMeasure X) (ν : ProbabilityMeasure Θ)
    (μ : (Fin m → X) → (v : V) → ProbabilityMeasure (α v))
    (weights : (Fin m → X) → (v : V) → α v → ℕ)
    (hweights : ∀ S v, ∑ a, weights S v a = L)
    (hweights_measurable : ∀ v a, Measurable (fun S => weights S v a))
    (hμ : ∀ S v a, (μ S v : Measure (α v)) {a} = (weights S v a : ℝ≥0∞) / L)
    (vbl : ι → Finset V) (bad : ι → Set ((v : V) → α v))
    (hlocal : ∀ e a b, (∀ v ∈ vbl e, a v = b v) → (a ∈ bad e ↔ b ∈ bad e))
    (Γ : SimpleGraph ι) [DecidableRel Γ.Adj]
    (hgraph : ∀ e f, e ≠ f → ¬Disjoint (vbl e) (vbl f) → Γ.Adj e f)
    (choose : Θ → List (ι × ((v : V) → α v)) → ((v : V) → α v) → Option ι)
    (hchoose : ∀ θ history a, match choose θ history a with
      | some e => a ∈ bad e
      | none => ∀ e, a ∉ bad e)
    (A : ℕ → SeededSampleAlgorithm X (Θ × EnumerationSeed α L)
      (Option ((v : V) → α v)) m)
    (hseed : ∀ B, (A B).seedLaw =
      ((ν : Measure Θ).prod
        (enumerationLaw α L : Measure (EnumerationSeed α L))).toProbabilityMeasure)
    (houtput : ∀ B ω S, (A B).outputKernel (ω, S) = Measure.dirac
      (boundedRun vbl choose ω.1
        (fun v k => correlatedDraw (weights S v) (ω.2 (v, k))) B (fun _ => 0) []))
    (good : Set (Fin m → X)) (hgood_measurable : MeasurableSet good) (p : ℝ) (d : ℕ)
    (hgood : ∀ S ∈ good, (∀ e, Γ.degree e ≤ d) ∧
      ∀ e, ((Measure.pi fun v => (μ S v : Measure (α v))) (bad e)).toReal ≤ p)
    (hlll : Real.exp 1 * p * (d + 1) ≤ 1) :
    let sampleLaw := Measure.pi fun _ : Fin m => (D : Measure X)
    ∀ B : ℕ,
      (A B).IsReplicable {D}
        (ENNReal.ofReal (4 * ∑ v, ∫ SS : (Fin m → X) × (Fin m → X),
          MathlibExt.Probability.TotalVariationDistance.totalVariationDist
            (μ SS.1 v : Measure (α v)) (μ SS.2 v : Measure (α v))
            ∂sampleLaw.prod sampleLaw) + sampleLaw goodᶜ) ∧
      (A B).IsAccurate {D}
        (fun _ => {y | ∃ a, y = some a ∧ ∀ e, a ∉ bad e})
        (ENNReal.ofReal ((Fintype.card ι : ℝ) / ((d + 1) * (B + 1))) + sampleLaw goodᶜ)

end Cslib.MachineLearning.PACLearning.ReplicableMoserTardos
