/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Tactic.NormNum

/-!
# Posterior ranking in a diagnostic network

A posterior ranks disease presence, not the number of observed symptoms the disease can
cause. In the example, two independent diseases each suffice to produce both symptoms.
A third, unrelated disease has a larger posterior than one of these two causes.

The observations are binary. A background outcome fixes the risks, factual disease states
and any noise in the symptom responses. A response gives the symptom after setting the
disease states, with any intermediate effects included. The consistency argument needs
only a finite joint law. The counterexample uses a three-layer network with a constant
risk, independent disease indicators and deterministic symptom nodes.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Epidemiology.PosteriorRank

open Convexity

/-- A finite-support law on background outcomes, binary risks and diseases, and the binary
symptom response to a disease configuration at fixed background. At the factual configuration
`active ω` the response gives the observed signs. -/
structure Network (Ω R D S : Type) where
  law : StdSimplex ℝ Ω
  risk : Ω → R → Bool
  active : Ω → D → Bool
  response : Ω → (D → Bool) → S → Bool

/-- Partial observations of risk factors and symptoms. `some false` records absence,
whereas `none` leaves the bit unobserved. -/
structure Evidence (R S : Type) where
  risks : R → Option Bool
  symptoms : S → Option Bool

variable {Ω R D S : Type} [Fintype Ω] [Fintype S] (N : Network Ω R D S)

/-- Every observed risk and symptom agrees with the factual state at `ω`. -/
def fits (e : Evidence R S) (ω : Ω) : Prop :=
  (∀ r b, e.risks r = some b → N.risk ω r = b) ∧
  (∀ s b, e.symptoms s = some b → N.response ω (N.active ω) s = b)

open Classical in
/-- The probability of an event under the network's finite law. -/
def massOf (p : Ω → Prop) : ℝ := ∑ ω with p ω, N.law.weights ω

/-- Probability of disease presence conditional on the observations. At null evidence the
ratio is zero by convention and is not used to rank diseases. -/
def posterior (e : Evidence R S) (d : D) : ℝ :=
  massOf N (fun ω => fits N e ω ∧ N.active ω d = true) / massOf N (fits N e)

/-- At some positive-mass background, turning on `d` while fixing all other disease bits
can change symptom `s` from absent to present. -/
def canCause (d : D) (s : S) : Prop :=
  ∃ (ω : Ω) (a b : D → Bool), 0 < N.law.weights ω ∧
    a d = false ∧ b d = true ∧ (∀ i, i ≠ d → a i = b i) ∧
    N.response ω a s = false ∧ N.response ω b s = true

open Classical in
/-- The observed positive symptoms that `d` can cause. -/
def explains (e : Evidence R S) (d : D) : Finset S :=
  Finset.univ.filter fun s => e.symptoms s = some true ∧ canCause N d s

/-- At each positive-probability observation the scores are a common positive multiple of
the disease posteriors. -/
def consistent (score : Evidence R S → D → ℝ) : Prop :=
  ∀ e, 0 < massOf N (fits N e) → ∃ c : ℝ, 0 < c ∧ ∀ d, score e d = c * posterior N e d

/-- At positive-probability evidence a disease explaining no present sign scores zero. -/
def causal (score : Evidence R S → D → ℝ) : Prop :=
  ∀ e, 0 < massOf N (fits N e) → ∀ d, explains N e d = ∅ → score e d = 0

/-- At positive-probability evidence explaining strictly more present signs gives a higher score. -/
def simple (score : Evidence R S → D → ℝ) : Prop :=
  ∀ e, 0 < massOf N (fits N e) → ∀ i j, (explains N e i).card < (explains N e j).card →
    score e i < score e j

private abbrev Outcome := Fin 4 × Fin 4 × Fin 2

-- Independent uniform coordinates give diseases 0, 1 and 2 probabilities 3/4, 1/4 and 1/2.
private def exampleNet : Network Outcome Unit (Fin 3) (Fin 2) where
  law := StdSimplex.barycenter
  risk _ _ := false
  active w i := if i = 0 then decide (w.1 < 3) else if i = 1 then decide (w.2.1 = 0)
    else decide (w.2.2 = 0)
  response _ a _ := a 1 || a 2

private def both : Evidence Unit (Fin 2) := ⟨fun _ => none, fun _ => some true⟩

private lemma observed (w : Outcome) :
    fits exampleNet both w ↔ w.2.1 = 0 ∨ w.2.2 = 0 := by
  simp [fits, exampleNet, both]

private lemma uniform_mass (p q : Outcome → Prop) [DecidablePred q]
    (h : ∀ w, p w ↔ q w) :
    massOf exampleNet p = ((Finset.univ.filter q).card : ℝ) / 32 := by
  classical
  unfold massOf
  rw [Finset.filter_congr (fun w _ => h w)]
  simp only [exampleNet, StdSimplex.weights_barycenter_apply, Finset.sum_const, nsmul_eq_mul]
  norm_num [Outcome, Fintype.card_prod, div_eq_mul_inv]

private lemma example_scores :
    0 < massOf exampleNet (fits exampleNet both) ∧
    posterior exampleNet both 0 = 15 / 20 ∧ posterior exampleNet both 1 = 8 / 20 := by
  have total := uniform_mass _ _ observed
  have first := uniform_mass (fun w => fits exampleNet both w ∧ exampleNet.active w 0 = true)
    (fun w => (w.2.1 = 0 ∨ w.2.2 = 0) ∧ w.1 < 3) (by intro w; rw [observed]; simp [exampleNet])
  have second := uniform_mass (fun w => fits exampleNet both w ∧ exampleNet.active w 1 = true)
    (fun w => w.2.1 = 0) (by
      intro w
      rw [observed]
      have h : exampleNet.active w 1 = true ↔ w.2.1 = 0 := by simp [exampleNet]
      exact ⟨fun he => h.mp he.2, fun he => ⟨Or.inl he, h.mpr he⟩⟩)
  have ht : (Finset.univ.filter (fun w : Outcome => w.2.1 = 0 ∨ w.2.2 = 0)).card = 20 := by
    decide
  have ha : (Finset.univ.filter (fun w : Outcome =>
      (w.2.1 = 0 ∨ w.2.2 = 0) ∧ w.1 < 3)).card = 15 := by decide
  have hb : (Finset.univ.filter (fun w : Outcome => w.2.1 = 0)).card = 8 := by decide
  norm_num [posterior, total, first, second, ht, ha, hb]

private lemma explains_none : explains exampleNet both 0 = ∅ := by
  have h (s : Fin 2) : ¬ canCause exampleNet 0 s := by
    rintro ⟨w, a, b, _, _, _, same, off, on⟩
    change (a 1 || a 2) = false at off
    change (b 1 || b 2) = true at on
    rw [same 1 (by decide), same 2 (by decide), on] at off
    contradiction
  simp [explains, h]

private lemma explains_both : explains exampleNet both 1 = Finset.univ := by
  have h (s : Fin 2) : canCause exampleNet 1 s := by
    refine ⟨(0, 0, 0), fun _ => false, fun i => decide (i = 1), ?_, rfl, rfl,
      fun i hi => by simp [hi], rfl, rfl⟩
    norm_num [exampleNet, StdSimplex.weights_barycenter_apply, Outcome, Fintype.card_prod]
  simp [explains, both, h]

/-- The posterior satisfies consistency for every finite outcome law and all positive-mass
evidence. Causality and simplicity both fail as general requirements: one network on 32
outcomes with one risk factor, three diseases and two symptoms violates both. Causality
requires a zero score when no present symptom can be caused, and simplicity rewards a
strictly larger number of explainable present symptoms. The example is derived here.

Source: J. G. Richens, C. M. Lee, S. Johri, *Improving the accuracy of medical diagnosis
with causal machine learning*, Nature Communications 11 (2020), Introduction (Associative
diagnosis, Example 1), Results, Principles for diagnostic reasoning (remark after the three
desiderata), https://doi.org/10.1038/s41467-020-17419-7 (PMC7419549) (not read; unverified) -/
theorem onlyConsistency :
    (∀ (A R D S : Type) [Fintype A] (M : Network A R D S), consistent M (posterior M)) ∧
    ∃ M : Network (Fin 4 × Fin 4 × Fin 2) Unit (Fin 3) (Fin 2),
      ¬ causal M (posterior M) ∧ ¬ simple M (posterior M) := by
  constructor
  · intro A R D S _ M e _
    exact ⟨1, one_pos, fun _ => (one_mul _).symm⟩
  refine ⟨exampleNet, ?_⟩
  obtain ⟨he, ha, hb⟩ := example_scores
  constructor
  · intro h
    have hz := h both he 0 explains_none
    norm_num [ha] at hz
  · intro h
    have hlt := h both he 0 1 (by simp [explains_none, explains_both])
    norm_num [ha, hb] at hlt

end Domains.Biology.Epidemiology.PosteriorRank
