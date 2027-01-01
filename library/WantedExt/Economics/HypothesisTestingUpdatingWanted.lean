/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

namespace WantedExt.Economics.HypothesisTestingUpdatingWanted

open scoped BigOperators

abbrev Event (Ω : Type*) := {A : Set Ω // A.Nonempty}

abbrev Act (Ω X : Type*) := Ω → X

abbrev Family (Ω X : Type*) := Event Ω → Act Ω X → Act Ω X → Prop

theorem wholeEvent_nonempty (Ω : Type*) [Nonempty Ω] : (Set.univ : Set Ω).Nonempty :=
  Set.univ_nonempty

def wholeEvent (Ω : Type*) [Nonempty Ω] : Event Ω :=
  ⟨Set.univ, wholeEvent_nonempty Ω⟩

theorem mixture_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : Set V) (hX : Convex ℝ X) (α : Set.Icc (0 : ℝ) 1) (x y : X) :
    (α : ℝ) • (x : V) + (1 - (α : ℝ)) • (y : V) ∈ X := by
  exact hX x.property y.property α.property.1 (sub_nonneg.mpr α.property.2)
    (by rw [add_comm, sub_add_cancel])

def mixture {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : Set V) (hX : Convex ℝ X) (α : Set.Icc (0 : ℝ) 1) (x y : X) : X :=
  ⟨(α : ℝ) • (x : V) + (1 - (α : ℝ)) • (y : V), mixture_mem X hX α x y⟩

def mixActs {Ω V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : Set V) (hX : Convex ℝ X) (α : Set.Icc (0 : ℝ) 1)
    (f g : Act Ω X) : Act Ω X :=
  fun ω => mixture X hX α (f ω) (g ω)

open Classical in
noncomputable def patch {Ω X : Type*} (A : Set Ω) (f g : Act Ω X) : Act Ω X :=
  A.piecewise f g

def Null {Ω X : Type*} (R : Act Ω X → Act Ω X → Prop) (B : Set Ω) : Prop :=
  ∀ f g, R (patch B f g) g ∧ R g (patch B f g)

def WellBehaved {Ω V : Type*} [Nonempty Ω] [AddCommGroup V] [Module ℝ V]
    (X : Set V) (hX : Convex ℝ X) (R : Family Ω X) : Prop :=
  ∀ A,
    (∀ f g h, IsClosed {α : Set.Icc (0 : ℝ) 1 | R A (mixActs X hX α f g) h} ∧
      IsClosed {α : Set.Icc (0 : ℝ) 1 | R A h (mixActs X hX α f g)}) ∧
    (∀ f g h (α : Set.Icc (0 : ℝ) 1), 0 < (α : ℝ) → (α : ℝ) < 1 →
      (R A f g ↔ R A (mixActs X hX α f h) (mixActs X hX α g h))) ∧
    (∀ f g, (∀ ω, R A (fun _ => f ω) (fun _ => g ω)) → R A f g) ∧
    (∀ x y : X, R A (fun _ => x) (fun _ => y) ↔
      R (wholeEvent Ω) (fun _ => x) (fun _ => y))

def Consequentialism {Ω X : Type*} (R : Family Ω X) : Prop :=
  ∀ A f g, (∀ ω ∈ A.val, f ω = g ω) → R A f g ∧ R A g f

def DynamicCoherence {Ω X : Type*} (R : Family Ω X) : Prop :=
  ∀ (n : ℕ) (A : Fin (n + 1) → Event Ω),
    (∀ i : Fin n, Null (R (A i.castSucc)) (A i.succ).valᶜ) →
    Null (R (A (Fin.last n))) (A 0).valᶜ → R (A 0) = R (A (Fin.last n))

def DynamicConsistency {Ω X : Type*} [Nonempty Ω] (R : Family Ω X) : Prop :=
  ∀ A, ¬ Null (R (wholeEvent Ω)) A.val →
    ∀ f g, R A f g ↔ R (wholeEvent Ω) (patch A.val f g) g

open Classical in
noncomputable def eventProbability {Ω : Type*} [Fintype Ω]
    (π : PMF Ω) (A : Set Ω) : ℝ :=
  ∑ ω, if ω ∈ A then (π ω).toReal else 0

noncomputable def expectedUtility {Ω X : Type*} [Fintype Ω]
    (u : X → ℝ) (π : PMF Ω) (f : Act Ω X) : ℝ :=
  ∑ ω, (π ω).toReal * u (f ω)

noncomputable def evidence {Ω : Type*} [Fintype Ω]
    (ρ : PMF (PMF Ω)) (A : Set Ω) : ℝ :=
  ∑' π : PMF Ω, eventProbability π A * (ρ π).toReal

open Classical in
def BayesianUpdate {Ω : Type*} [Fintype Ω]
    (π : PMF Ω) (A : Set Ω) (q : PMF Ω) : Prop :=
  0 < eventProbability π A ∧
    ∀ ω, (q ω).toReal = if ω ∈ A then (π ω).toReal / eventProbability π A else 0

def HypothesisPosterior {Ω : Type*} [Fintype Ω]
    (ρ : PMF (PMF Ω)) (A : Set Ω) (σ : PMF (PMF Ω)) : Prop :=
  0 < evidence ρ A ∧
    ∀ π, (σ π).toReal = eventProbability π A * (ρ π).toReal / evidence ρ A

def Representation {Ω V : Type*} [Fintype Ω] [Nonempty Ω]
    [AddCommGroup V] [Module ℝ V] (X : Set V) (hX : Convex ℝ X)
    (R : Family Ω X) (u : X → ℝ) (ρ : PMF (PMF Ω)) (ε : ℝ) : Prop :=
  (∃ x y, u x ≠ u y) ∧
    (∀ (α : Set.Icc (0 : ℝ) 1) (x y : X),
      u (mixture X hX α x y) = (α : ℝ) * u x + (1 - (α : ℝ)) * u y) ∧
    ρ.support.Finite ∧ 0 ≤ ε ∧ ε < 1 ∧
    ∃ π : Event Ω → PMF Ω,
      (∀ A f g, R A f g ↔ expectedUtility u (π A) g ≤ expectedUtility u (π A) f) ∧
      {q : PMF Ω | IsMaxOn (fun p => ρ p) Set.univ q} = {π (wholeEvent Ω)} ∧
      (∀ A, (ε < eventProbability (π (wholeEvent Ω)) A.val →
        BayesianUpdate (π (wholeEvent Ω)) A.val (π A)) ∧
        (eventProbability (π (wholeEvent Ω)) A.val ≤ ε →
          ∃ (σ : PMF (PMF Ω)) (p : PMF Ω),
            HypothesisPosterior ρ A.val σ ∧
            {q : PMF Ω | IsMaxOn (fun r => σ r) Set.univ q} = {p} ∧
            BayesianUpdate p A.val (π A)))

def MinimalRepresentation {Ω V : Type*} [Fintype Ω] [Nonempty Ω]
    [AddCommGroup V] [Module ℝ V] (X : Set V) (hX : Convex ℝ X)
    (R : Family Ω X) (u : X → ℝ) (ρ : PMF (PMF Ω)) (ε : ℝ) : Prop :=
  Representation X hX R u ρ ε ∧
    ∀ ε' : ℝ, 0 ≤ ε' → ε' < 1 → ε' < ε → ¬ Representation X hX R u ρ ε'

/-- **Axiomatization of hypothesis-testing updating.** Let `Ω` be finite and nonempty and
let `X` be a nonempty convex subset of a real vector space. Index a family of complete,
transitive, nondegenerate preferences on acts `Ω → X` by the nonempty subsets of `Ω` only.
The family satisfies well-behaved preferences (mixture continuity in both directions,
independence for coefficients strictly between zero and one, statewise monotonicity,
and agreement on constant acts), consequentialism, and dynamic coherence if and only if
it admits a minimal hypothesis-testing representation. Such a representation has a
nonconstant mixture-affine utility, a finitely supported probability over state probabilities,
a threshold in `[0,1)`, and conditional expected-utility beliefs. Its unconditional belief
is the unique prior mode. Above the threshold it updates that belief by Bayes' rule;
otherwise it updates the unique mode of the posterior over hypotheses. Every Bayesian
normalization requires positive evidence. Minimality keeps the utility and hypothesis
distribution fixed. For every minimal representation, the threshold is zero if and only
if dynamic consistency holds for all events nonnull under the unconditional preference.

Source: P. Ortoleva, *Modeling the change of paradigm: non-Bayesian reactions to unexpected
news*, American Economic Review 102(6) (2012), 2410–2436,
https://doi.org/10.1257/aer.102.6.2410, Sections II–III, Definitions 1–3 and Theorem 1. -/
public theorem_wanted hypothesisTestingUpdating_iff {Ω V : Type*} [Fintype Ω] [Nonempty Ω]
    [AddCommGroup V] [Module ℝ V] (X : Set V) (hXne : X.Nonempty) (hX : Convex ℝ X)
    (R : Family Ω X) (hcomplete : ∀ A f g, R A f g ∨ R A g f)
    (htransitive : ∀ A, IsTrans (Act Ω X) (R A))
    (hnondegenerate : ∀ A, ∃ f g, R A f g ∧ ¬ R A g f) :
    ((WellBehaved X hX R ∧ Consequentialism R ∧ DynamicCoherence R) ↔
      ∃ (u : X → ℝ) (ρ : PMF (PMF Ω)) (ε : ℝ), MinimalRepresentation X hX R u ρ ε) ∧
    (∀ (u : X → ℝ) (ρ : PMF (PMF Ω)) (ε : ℝ),
      MinimalRepresentation X hX R u ρ ε → (ε = 0 ↔ DynamicConsistency R))

end WantedExt.Economics.HypothesisTestingUpdatingWanted
