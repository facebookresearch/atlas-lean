/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Preference.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Defs

@[expose] public section

open Set MeasureTheory
open scoped ENNReal Topology BigOperators

namespace Economics.Misspecification

universe u v

structure Setting where
  State : Type u
  Space : Type v
  group : AddCommGroup Space
  realModule : Module ℝ Space
  states_nonempty : Nonempty State
  events : Set (Set State)
  event_algebra : IsSetAlgebra events
  events_nontrivial : ∃ A ∈ events, A.Nonempty ∧ Aᶜ.Nonempty
  consequences : Set Space
  consequences_nonempty : consequences.Nonempty
  consequences_convex : Convex ℝ consequences

attribute [instance] Setting.group Setting.realModule Setting.states_nonempty

def Probability (D : Setting) :=
  {p : AddContent ℝ D.events // p univ = 1 ∧
    (∀ A ∈ D.events, 0 ≤ p A) ∧ (∀ A ∉ D.events, p A = 0)}

def coordinates (D : Setting) (p : Probability D) : D.events → ℝ :=
  fun A => p.1 A.1

instance (D : Setting) : TopologicalSpace (Probability D) :=
  TopologicalSpace.induced (coordinates D) inferInstance

def CountablyAdditive (D : Setting) (p : Probability D) : Prop :=
  ∀ A : ℕ → Set D.State, (∀ n, A n ∈ D.events) →
    (⋃ n, A n) ∈ D.events → Pairwise (fun i j => Disjoint (A i) (A j)) →
    ENNReal.ofReal (p.1 (⋃ n, A n)) = ∑' n, ENNReal.ofReal (p.1 (A n))

def Model (D : Setting) := {p : Probability D // CountablyAdditive D p}

instance (D : Setting) : TopologicalSpace (Model D) :=
  TopologicalSpace.induced (fun q : Model D => q.1) inferInstance

def Proper (D : Setting) (collection : Set (Set (Model D))) : Prop :=
  (∀ Q ∈ collection, Q.Nonempty ∧ IsCompact Q) ∧
  (∀ q : Model D, {q} ∈ collection) ∧
  ∀ q r : Model D, ∃ Q ∈ collection, q ∈ Q ∧ r ∈ Q

def IsAct (D : Setting) (f : D.State → D.Space) : Prop :=
  (range f).Finite ∧ (∀ s, f s ∈ D.consequences) ∧
  ∀ x : D.Space, {s | f s = x} ∈ D.events

abbrev constant (D : Setting) (x : D.Space) : D.State → D.Space := Function.const D.State x

abbrev mix (D : Setting) (a : ℝ) (f g : D.State → D.Space) : D.State → D.Space :=
  AffineMap.lineMap g f a

abbrev Relation (D : Setting) := (D.State → D.Space) → (D.State → D.Space) → Prop

abbrev indifferent (D : Setting) (R : Relation D) (f g : D.State → D.Space) : Prop :=
  AntisymmRel R f g

abbrev strict (D : Setting) (R : Relation D) (f g : D.State → D.Space) : Prop :=
  MathlibExt.Economics.PreferenceRelation.StrictPref R f g

def closedMixtures (D : Setting) (R : Relation D)
    (f g h : D.State → D.Space) : Prop :=
  IsClosed {a : Icc (0 : ℝ) 1 | R (mix D a.1 f g) h} ∧
  IsClosed {a : Icc (0 : ℝ) 1 | R h (mix D a.1 f g)}

def Preference (D : Setting) (R : Relation D) : Prop :=
  (∀ f, IsAct D f → R f f) ∧
  (∀ f g h, IsAct D f → IsAct D g → IsAct D h → R f g → R g h → R f h) ∧
  (∀ f g, IsAct D f → IsAct D g →
    (∀ s, R (constant D (f s)) (constant D (g s))) → R f g) ∧
  (∀ x ∈ D.consequences, ∀ y ∈ D.consequences, ∀ z ∈ D.consequences,
    closedMixtures D R (constant D x) (constant D y) (constant D z)) ∧
  ∃ f g, IsAct D f ∧ IsAct D g ∧ strict D R f g

def ContinuousPreference (D : Setting) (R : Relation D) : Prop :=
  ∀ f g h, IsAct D f → IsAct D g → IsAct D h → closedMixtures D R f g h

def Unbounded (D : Setting) (R : Relation D) : Prop :=
  ∀ x ∈ D.consequences, ∀ y ∈ D.consequences,
    strict D R (constant D x) (constant D y) →
    ∃ z ∈ D.consequences, ∃ z' ∈ D.consequences,
      R (mix D (1 / 2) (constant D z) (constant D y)) (constant D x) ∧
      R (constant D y) (mix D (1 / 2) (constant D x) (constant D z'))

def Rational (D : Setting) (R : Relation D) : Prop :=
  Preference D R ∧
  (∀ f g, IsAct D f → IsAct D g → R f g ∨ R g f) ∧
  (∀ f, IsAct D f → ∃ x ∈ D.consequences, indifferent D R f (constant D x)) ∧
  ∀ x ∈ D.consequences, ∀ y ∈ D.consequences, ∀ z ∈ D.consequences,
    ∀ a ∈ Ioo (0 : ℝ) 1, indifferent D R (constant D x) (constant D y) →
      indifferent D R (mix D a (constant D x) (constant D z))
        (mix D a (constant D y) (constant D z))

def Dominance (D : Setting) (Q : Set (Model D)) (R : Relation D) : Prop :=
  Preference D R ∧ ContinuousPreference D R ∧
  (∀ x ∈ D.consequences, ∀ y ∈ D.consequences,
    R (constant D x) (constant D y) ∨ R (constant D y) (constant D x)) ∧
  (∀ q : Model D, Q = {q} →
    ∀ f g, IsAct D f → IsAct D g → R f g ∨ R g f) ∧
  (∀ f g, IsAct D f → IsAct D g →
    ∀ x ∈ D.consequences, ∀ y ∈ D.consequences, ∀ a ∈ Ioo (0 : ℝ) 1,
    R (mix D a f (constant D x)) (mix D a g (constant D x)) →
    R (mix D a f (constant D y)) (mix D a g (constant D y))) ∧
  ∀ f g h, IsAct D f → IsAct D g → IsAct D h →
    ∀ a ∈ Icc (0 : ℝ) 1, R f h → R g h → R (mix D a f g) h

def AffineUtility (D : Setting) (u : D.Space → ℝ) : Prop :=
  ∀ x ∈ D.consequences, ∀ y ∈ D.consequences, ∀ a ∈ Icc (0 : ℝ) 1,
    u (a • x + (1 - a) • y) = a * u x + (1 - a) * u y

noncomputable def expectation (D : Setting) (u : D.Space → ℝ)
    (p : Probability D) (f : D.State → D.Space) : ℝ := by
  classical
  exact if h : (range f).Finite then
    ∑ x ∈ h.toFinset, u x * p.1 {s | f s = x} else 0

def RiskUtility (D : Setting) (R : Relation D) (u : D.Space → ℝ) : Prop :=
  AffineUtility D u ∧
  (∀ x ∈ D.consequences, ∀ y ∈ D.consequences,
    R (constant D x) (constant D y) ↔ u y ≤ u x) ∧
  ∀ p : Probability D, ∀ f, IsAct D f →
    ∃ x ∈ D.consequences, u x = expectation D u p f

def closedConvexModels (D : Setting) (Q : Set (Model D)) : Set (Probability D) :=
  {p | coordinates D p ∈ closure (convexHull ℝ ((fun q : Model D => coordinates D q.1) '' Q))}

def Consistency (D : Setting) (M B : Relation D) : Prop :=
  ∀ f g, IsAct D f → IsAct D g → M f g → B f g

def Caution (D : Setting) (M B : Relation D) : Prop :=
  ∀ x ∈ D.consequences, ∀ f, IsAct D f → ¬ M f (constant D x) → B (constant D x) f

def ObjectiveCoherence (D : Setting) (Q : Set (Model D)) (M : Relation D) : Prop :=
  ∀ f g, IsAct D f → IsAct D g →
    (∀ q ∈ Q, q.1.1 {s | f s = g s} = 1) → indifferent D M f g

def SubjectiveCoherence (D : Setting) (Q : Set (Model D))
    (M B : Relation D) : Prop :=
  ∃ u : D.Space → ℝ, RiskUtility D B u ∧
    ∀ p : Probability D,
      (∀ f, IsAct D f → ∀ x ∈ D.consequences, ∀ xf ∈ D.consequences,
        u xf = expectation D u p f →
        strict D M (constant D x) (constant D xf) → strict D B (constant D x) f) ↔
      p ∈ closedConvexModels D Q

def ModelMonotonicity (D : Setting) (collection : Set (Set (Model D)))
    (M : Set (Model D) → Relation D) : Prop :=
  ∀ Q ∈ collection, ∀ Q' ∈ collection, Q' ⊆ Q →
    ∀ f g, IsAct D f → IsAct D g → M Q f g → M Q' f g

def Separability (D : Setting) (collection : Set (Set (Model D)))
    (M : Set (Model D) → Relation D) : Prop :=
  ∀ Q ∈ collection, ∀ f g, IsAct D f → IsAct D g →
    (∀ q ∈ Q, M {q} f g) → M Q f g

def CertaintyEquivalent (D : Setting) (M : Set (Model D) → Relation D)
    (f : D.State → D.Space) (q : Model D) (x : D.Space) : Prop :=
  x ∈ D.consequences ∧ indifferent D (M {q}) f (constant D x)

def ModelLowerSemicontinuity (D : Setting) (M : Set (Model D) → Relation D) : Prop :=
  ∀ f, IsAct D f →
    (∀ q : Model D, ∃ y, CertaintyEquivalent D M f q y) ∧
    ∀ x ∈ D.consequences,
      IsClosed {q : Model D | ∃ y, CertaintyEquivalent D M f q y ∧
        M {q} (constant D x) (constant D y)}

def Robust (D : Setting) (collection : Set (Set (Model D)))
    (M B : Set (Model D) → Relation D) : Prop :=
  ModelMonotonicity D collection M ∧ Separability D collection M ∧
  ModelLowerSemicontinuity D M ∧
  ∀ Q ∈ collection,
    Dominance D Q (M Q) ∧ Unbounded D (M Q) ∧ Rational D (B Q) ∧
    ObjectiveCoherence D Q (M Q) ∧ SubjectiveCoherence D Q (M Q) (B Q) ∧
    Consistency D (M Q) (B Q) ∧ Caution D (M Q) (B Q)

def AbsolutelyContinuous (D : Setting) (p : Probability D) (q : Model D) : Prop :=
  ∀ A ∈ D.events, q.1.1 A = 0 → p.1 A = 0

def Divergence (D : Setting) (c : Probability D → Model D → ℝ≥0∞) : Prop :=
  LowerSemicontinuous (fun pq : Probability D × Model D => c pq.1 pq.2) ∧
  (∀ p q, c p q = 0 ↔ p = q.1) ∧
  ∀ p q, c p q < ⊤ → AbsolutelyContinuous D p q

def ConvexPenalty (D : Setting) (c : Probability D → Model D → ℝ≥0∞) : Prop :=
  ∀ p r t : Probability D, ∀ q : Model D, ∀ a ∈ Icc (0 : ℝ) 1,
    coordinates D t = a • coordinates D p + (1 - a) • coordinates D r →
    c t q ≤ ENNReal.ofReal a * c p q + ENNReal.ofReal (1 - a) * c r q

noncomputable def modelValue (D : Setting) (u : D.Space → ℝ)
    (c : Probability D → Model D → ℝ≥0∞) (q : Model D)
    (f : D.State → D.Space) : EReal :=
  ⨅ p : Probability D, (expectation D u p f : EReal) + (c p q : EReal)

noncomputable def setPenalty (D : Setting) (c : Probability D → Model D → ℝ≥0∞)
    (Q : Set (Model D)) (p : Probability D) : ℝ≥0∞ := ⨅ q ∈ Q, c p q

noncomputable def setValue (D : Setting) (u : D.Space → ℝ)
    (c : Probability D → Model D → ℝ≥0∞) (Q : Set (Model D))
    (f : D.State → D.Space) : EReal :=
  ⨅ p : Probability D, (expectation D u p f : EReal) + (setPenalty D c Q p : EReal)

def Representation (D : Setting) (collection : Set (Set (Model D)))
    (M B : Set (Model D) → Relation D) (u : D.Space → ℝ)
    (c : Probability D → Model D → ℝ≥0∞) : Prop :=
  AffineUtility D u ∧ (∀ r : ℝ, ∃ x ∈ D.consequences, u x = r) ∧
  Divergence D c ∧ ConvexPenalty D c ∧
  (∀ q : Model D, ∀ f, IsAct D f → ∃ p : Probability D,
    (expectation D u p f : EReal) + (c p q : EReal) = modelValue D u c q f) ∧
  ∀ Q ∈ collection,
    (∀ p : Probability D, ∃ q ∈ Q, c p q = setPenalty D c Q p) ∧
    (∀ f, IsAct D f → ∃ p : Probability D,
      (expectation D u p f : EReal) + (setPenalty D c Q p : EReal) = setValue D u c Q f) ∧
    ∀ f g, IsAct D f → IsAct D g →
      (M Q f g ↔ ∀ q ∈ Q, modelValue D u c q g ≤ modelValue D u c q f) ∧
      (B Q f g ↔ setValue D u c Q g ≤ setValue D u c Q f)

/-- **Representation of misspecification-robust two-preference families.**
For a proper collection of nonempty weak* compact sets of countably additive
probabilities on an event algebra containing an event with both it and its
complement nonempty, a two-preference family is robust
exactly when it admits an onto affine real utility and a lower semicontinuous
divergence, convex in its first argument, with the mental and behavioral
minimum representations in `Representation`. Utility is unique on the
consequence set up to a positive affine transformation; with utility fixed,
the divergence is unique. Finite additivity is expressed by `AddContent`,
weak* topology by real event coordinates, and signed objectives by `EReal`.
Every displayed minimum is required to be attained. Expected consequences
and singleton certainty equivalents are expressed independently of choice.

Source: S. Cerreia-Vioglio, L. P. Hansen, F. Maccheroni and M. Marinacci,
"Making decisions under model misspecification", Review of Economic Studies
(2026), Sections 2.1, 2.2, 3.2 and 4.1, Theorem 1,
https://doi.org/10.1093/restud/rdaf046. -/
theorem_wanted robust_twoPreference_representation
    (D : Setting) (collection : Set (Set (Model D))) (hproper : Proper D collection)
    (M B : Set (Model D) → Relation D) :
    (Robust D collection M B ↔
      ∃ (u : D.Space → ℝ) (c : Probability D → Model D → ℝ≥0∞),
        Representation D collection M B u c) ∧
    (∀ (u v : D.Space → ℝ) (c d : Probability D → Model D → ℝ≥0∞),
      Representation D collection M B u c → Representation D collection M B v d →
      ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, ∀ x ∈ D.consequences, v x = a * u x + b) ∧
    (∀ (u : D.Space → ℝ) (c d : Probability D → Model D → ℝ≥0∞),
      Representation D collection M B u c → Representation D collection M B u d → c = d)

end Economics.Misspecification
