/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ALC
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Card
import Mathlib.Logic.Hydra

/-!
# Correctness of the ALC tableau algorithm

This module defines the tableau algorithm for the description logic ALC with the empty TBox and
proves its correctness (`Cslib.Logic.Modal.ALC.TableauWanted.tableau_correct`): linear-work
negation normal form conversion (`8 * conceptSize` in the syntax-tree cost model of `normalize`),
termination on every finite set of ABoxes in NNF regardless of rule order and fresh individual
names, reachability of a terminal branch set, preservation of NNF and consistency across steps,
soundness and completeness of clash detection on terminal sets, and the reduction of concept
satisfiability to singleton ABox consistency.

## Main definitions

* `Cslib.Logic.Modal.ALC.TableauWanted.IsNNF`: concepts in negation normal form.
* `Cslib.Logic.Modal.ALC.TableauWanted.conceptSize`: number of nodes in a concept's syntax tree.
* `Cslib.Logic.Modal.ALC.TableauWanted.normalize`: polarity-based NNF conversion with work counter.
* `Cslib.Logic.Modal.ALC.TableauWanted.Expansion`, `Step`: the four ALC tableau rules and branch
  replacement on finite sets of ABoxes.
* `Cslib.Logic.Modal.ALC.TableauWanted.tableau_correct`: termination, soundness, completeness and
  normalization correctness.

## Implementation notes

Baader and Sattler (2001) state linear-time NNF conversion without an explicit cost model (§3,
p. 7), the four transformation rules and finite sets of ABoxes (Fig. 1 and Def. 3, p. 7),
termination from a singleton concept start (Lemma 1(1), p. 8) and from a singleton NNF ABox
(§3.2, p. 10), one-step consistency preservation for arbitrary finite sets of ABoxes
(Lemma 1(2), p. 8), clash inconsistency (Lemma 1(3), p. 8), and canonical-model consistency of
complete open ABoxes (Lemma 1(4), p. 8). The explicit syntax-tree work counter with bound
`8 * conceptSize` in `normalize`, and termination (`Acc`) together with reachability of a terminal
set from every finite set of NNF ABoxes, are ATLAS-specific formulations proved here.

Termination for arbitrary finite sets of ABoxes (including ABoxes with cyclic role assertions) is
proved by tracking, for each single ABox `A₀`, a fixed finite subconcept closure `Sub` of `A₀`,
the maximum concept size `K`, the initial individuals `V₀` and initial role assertions `E₀`. Along
any branch expansion from `A₀`, each newly generated individual `y` is assigned depth
`d y = d x + 1`, parent `x` and triggering existential restriction `∃r.C ∈ Sub`. Freshness and the
`→_∃` side condition keep the map `y ↦ (par y, wit y)` injective on non-initial individuals, while
every assertion `C(z)` satisfies `conceptSize C + d z ≤ K`. This bounds the number of individuals
and distinct assertions uniformly across all choices of fresh names, giving accessibility of single
ABox expansion; accessibility of `Step` on finite branch sets then follows via
`Relation.CutExpand` (`Mathlib.Logic.Hydra`).

Completeness constructs the canonical interpretation over `ULift.{d} ℕ`, so the witness domain
lives in any target universe `d`.

## References

* [F. Baader and U. Sattler, *An Overview of Tableau Algorithms for Description Logics*
  (§3, Fig. 1 and Def. 3, p. 7; Lemma 1(1)–(4), p. 8; §3.2, p. 10)][baader2001tableau]
-/

@[expose] public section

namespace Cslib.Logic.Modal.ALC.TableauWanted

open Cslib.Logic HasDynamicDiamond HasDynamicBox

universe u v d

/-- NNF uses the derived ALC conjunction and universal restriction as constructors;
only atomic concepts may be explicitly negated. Truth and falsity use atomic abbreviations. -/
inductive IsNNF (ConceptName : Type u) (Role : Type v) : Concept ConceptName Role → Prop where
  | atom (p : ConceptName) : IsNNF ConceptName Role (.atom p)
  | negAtom (p : ConceptName) : IsNNF ConceptName Role (.not (.atom p))
  | conj {C D : Concept ConceptName Role} (hC : IsNNF ConceptName Role C)
      (hD : IsNNF ConceptName Role D) : IsNNF ConceptName Role (C.and D)
  | disj {C D : Concept ConceptName Role} (hC : IsNNF ConceptName Role C)
      (hD : IsNNF ConceptName Role D) : IsNNF ConceptName Role (C.or D)
  | existsRole (r : Role) {C : Concept ConceptName Role} (hC : IsNNF ConceptName Role C) :
      IsNNF ConceptName Role (dynDiamond r C)
  | forallRole (r : Role) {C : Concept ConceptName Role} (hC : IsNNF ConceptName Role C) :
      IsNNF ConceptName Role (dynBox r C)

/-- Number of nodes in the unary concept's primitive syntax tree. -/
def conceptSize {ConceptName : Type u} {Role : Type v} : Concept ConceptName Role → ℕ
  | .atom _ => 1
  | .false => 1
  | .not C => conceptSize C + 1
  | .or C D => conceptSize C + conceptSize D + 1
  | .triangle _ Cs => conceptSize (Cs PUnit.unit) + 1

/-- Polarity-based NNF conversion with an instrumented syntax-tree work counter.
Each node visit and primitive output constructor costs one unit; unary child lookup and
constant child-map construction also cost one unit. Names are unit-cost symbols.
The atom `p` supplies the page's truth and falsity abbreviations. -/
def normalize {ConceptName : Type u} {Role : Type v} (p : ConceptName) :
    Bool → Concept ConceptName Role → Concept ConceptName Role × ℕ
  | b, .atom q => if b then (.atom q, 2) else (.not (.atom q), 3)
  | b, .false =>
      let atom : Concept ConceptName Role := .atom p
      if b then (atom.and atom.not, 8)
      else (atom.or atom.not, 5)
  | b, .not C =>
      let n := normalize p (!b) C
      (n.1, n.2 + 1)
  | b, .or C D =>
      let n := normalize p b C
      let m := normalize p b D
      if b then (n.1.or m.1, n.2 + m.2 + 2)
      else (n.1.and m.1, n.2 + m.2 + 5)
  | b, .triangle r Cs =>
      let n := normalize p b (Cs PUnit.unit)
      if b then (dynDiamond r n.1, n.2 + 4)
      else (dynBox r n.1, n.2 + 6)

/-- For every concept `C`, `normalize p true C` returns a concept in NNF that holds at exactly the
same elements as `C` in every interpretation, and its work count is at most `8 * conceptSize C`.
The concept name `p` supplies truth and falsity as `p ⊔ ¬p` and `p ⊓ ¬p`. -/
def NormalizationCorrect {ConceptName : Type u} {Role : Type v} (p : ConceptName) : Prop :=
  ∀ C : Concept ConceptName Role,
    IsNNF ConceptName Role (normalize p true C).1 ∧
    (∀ (I : Interpretation.{u, v, 0, d} ConceptName Role Empty) (x : I.Domain),
      Satisfies I.modal x (normalize p true C).1 ↔ Satisfies I.modal x C) ∧
    (normalize p true C).2 ≤ 8 * conceptSize C

/-- A fresh natural-number name occurs in no concept assertion or role endpoint. -/
def Fresh {ConceptName : Type u} {Role : Type v}
    (y : ℕ) (A : ABox ConceptName Role ℕ) : Prop :=
  ∀ α ∈ A, match α with
    | .concept _ x => y ≠ x
    | .role _ x z => y ≠ x ∧ y ≠ z

/-- The four expansion rules. An ABox A expands to the listed branches when the rule's condition
holds: (⊓) (C ⊓ D)(x) is in A but not both C(x) and D(x) are: one branch, A with C(x) and D(x)
added; (⊔) (C ⊔ D)(x) is in A and neither C(x) nor D(x) is: two branches, A with C(x) added and A
with D(x) added; (∃) (∃r.C)(x) is in A, no z has both C(z) and r(x, z) in A, and y is a fresh name
of A: one branch, A with C(y) and r(x, y) added; (∀) (∀r.C)(x) and r(x, y) are in A but C(y) is
not: one branch, A with C(y) added. Individual names are natural numbers. Lists represent
assertion sets through membership; their order and repetitions have no semantic significance. -/
inductive Expansion (ConceptName : Type u) (Role : Type v) :
    ABox ConceptName Role ℕ → List (ABox ConceptName Role ℕ) → Prop where
  | conj {A : ABox ConceptName Role ℕ} {C D : Concept ConceptName Role} {x : ℕ}
      (h : Assertion.concept (C.and D) x ∈ A)
      (missing : ¬ (Assertion.concept C x ∈ A ∧ Assertion.concept D x ∈ A)) :
      Expansion ConceptName Role A [[.concept C x, .concept D x] ++ A]
  | disj {A : ABox ConceptName Role ℕ} {C D : Concept ConceptName Role} {x : ℕ}
      (h : Assertion.concept (C.or D) x ∈ A)
      (missingC : Assertion.concept C x ∉ A) (missingD : Assertion.concept D x ∉ A) :
      Expansion ConceptName Role A [.concept C x :: A, .concept D x :: A]
  | existsRole {A : ABox ConceptName Role ℕ} {C : Concept ConceptName Role}
      {r : Role} {x y : ℕ} (h : Assertion.concept (dynDiamond r C) x ∈ A)
      (missing : ¬ ∃ z : ℕ, Assertion.concept C z ∈ A ∧ Assertion.role r x z ∈ A)
      (fresh : Fresh y A) :
      Expansion ConceptName Role A [[.concept C y, .role r x y] ++ A]
  | forallRole {A : ABox ConceptName Role ℕ} {C : Concept ConceptName Role}
      {r : Role} {x y : ℕ} (h : Assertion.concept (dynBox r C) x ∈ A)
      (edge : Assertion.role r x y ∈ A) (missing : Assertion.concept C y ∉ A) :
      Expansion ConceptName Role A [.concept C y :: A]

/-- Finite sets of ABoxes. -/
abbrev Branches (ConceptName : Type u) (Role : Type v) :=
  Finset (ABox ConceptName Role ℕ)

/-- Replace exactly the selected branch by the one or two alternatives of an expansion. -/
def Step {ConceptName : Type u} {Role : Type v}
    (S T : Branches ConceptName Role) : Prop := by
  classical
  exact ∃ A ∈ S, ∃ Bs, Expansion ConceptName Role A Bs ∧ T = S.erase A ∪ Bs.toFinset

/-- All concept assertions of the ABox are in NNF. -/
def NNFBox {ConceptName : Type u} {Role : Type v} (A : ABox ConceptName Role ℕ) : Prop :=
  ∀ (C : Concept ConceptName Role) (x : ℕ),
    Assertion.concept C x ∈ A → IsNNF ConceptName Role C

/-- Every branch is in NNF. -/
def NNFBranches {ConceptName : Type u} {Role : Type v}
    (S : Branches ConceptName Role) : Prop :=
  ∀ A ∈ S, NNFBox A

/-- A finite set of branches is consistent when some branch in it is consistent, that is, has a
model, with the empty TBox. -/
def CollectionConsistent {ConceptName : Type u} {Role : Type v}
    (S : Branches ConceptName Role) : Prop :=
  ∃ A ∈ S, Consistent.{u, v, 0, d} [] A

/-- A complete ABox admits no expansion. -/
def Complete {ConceptName : Type u} {Role : Type v} (A : ABox ConceptName Role ℕ) : Prop :=
  ¬ ∃ Bs, Expansion ConceptName Role A Bs

/-- A closed branch contains an atomic clash at one individual. -/
def Closed {ConceptName : Type u} {Role : Type v} (A : ABox ConceptName Role ℕ) : Prop :=
  ∃ (p : ConceptName) (x : ℕ),
    Assertion.concept (.atom p) x ∈ A ∧ Assertion.concept (.not (.atom p)) x ∈ A

/-- Open means clash-free, whether or not the branch is complete. -/
def Open {ConceptName : Type u} {Role : Type v} (A : ABox ConceptName Role ℕ) : Prop :=
  ¬ Closed A

/-- Saturation stops exactly when every branch is complete. -/
def Terminal {ConceptName : Type u} {Role : Type v} (S : Branches ConceptName Role) : Prop :=
  ∀ A ∈ S, Complete A

/-- Holds when some branch in the set is open (clash-free). This syntactic check can hold before
expansion on an unsatisfiable branch that has no atomic clash yet (such as a branch containing
`(P ⊓ ¬P)(0)`); it represents the algorithm's satisfiable answer only on a terminal branch set
reached from an NNF input. -/
def Accepts {ConceptName : Type u} {Role : Type v} (S : Branches ConceptName Role) : Prop :=
  ∃ A ∈ S, Open A

/-- The initial branch set of the concept query for `C₀` at the individual `x₀`: the single branch
`{C₀(x₀)}`. -/
def initialConcept {ConceptName : Type u} {Role : Type v}
    (C₀ : Concept ConceptName Role) (x₀ : ℕ) : Branches ConceptName Role :=
  { [.concept C₀ x₀] }

/-! ### Part 1: Normalization correctness -/

section Normalization

private theorem normalize_spec {ConceptName : Type u} {Role : Type v} (p : ConceptName)
    (C : Concept ConceptName Role) :
    ∀ b : Bool,
      IsNNF ConceptName Role (normalize p b C).1 ∧
      (∀ (I : Interpretation.{u, v, 0, d} ConceptName Role Empty) (x : I.Domain),
        Satisfies I.modal x (normalize p b C).1 ↔
          if b then Satisfies I.modal x C else ¬ Satisfies I.modal x C) ∧
      (normalize p b C).2 ≤ 8 * conceptSize C := by
  induction C with
  | atom q =>
    intro b
    cases b with
    | true =>
      refine ⟨.atom q, fun _ _ => Iff.rfl, ?_⟩
      simp [normalize, conceptSize]
    | false =>
      refine ⟨.negAtom q, fun _ _ => Iff.rfl, ?_⟩
      simp [normalize, conceptSize]
  | false =>
    intro b
    cases b with
    | true =>
      refine ⟨.conj (.atom p) (.negAtom p), fun I x => ?_, ?_⟩
      · exact Satisfies.and_iff_and.trans
          ((and_congr Iff.rfl Satisfies.not_iff_not).trans (and_not_self_iff _))
      · simp [normalize, conceptSize]
    | false =>
      refine ⟨.disj (.atom p) (.negAtom p), fun I x => ?_, ?_⟩
      · exact Satisfies.or_iff_or.trans
          ((or_congr Iff.rfl Satisfies.not_iff_not).trans
            ⟨fun _ h => h, fun _ => Classical.em _⟩)
      · simp [normalize, conceptSize]
  | not C ih =>
    intro b
    obtain ⟨hNNF, hSem, hCost⟩ := ih (!b)
    cases b with
    | true =>
      refine ⟨hNNF, fun I x => ?_, ?_⟩
      · exact by simpa [normalize, Satisfies] using hSem I x
      · simp only [normalize, conceptSize]
        omega
    | false =>
      refine ⟨hNNF, fun I x => ?_, ?_⟩
      · have h := hSem I x
        simp only [Bool.not_false, ite_true] at h
        exact h.trans not_not.symm
      · simp only [normalize, conceptSize]
        omega
  | or C D ihC ihD =>
    intro b
    obtain ⟨hNNFC, hSemC, hCostC⟩ := ihC b
    obtain ⟨hNNFD, hSemD, hCostD⟩ := ihD b
    cases b with
    | true =>
      refine ⟨.disj hNNFC hNNFD, fun I x => ?_, ?_⟩
      · have hC : Satisfies I.modal x (normalize p true C).1 ↔ Satisfies I.modal x C := by
          simpa using hSemC I x
        have hD : Satisfies I.modal x (normalize p true D).1 ↔ Satisfies I.modal x D := by
          simpa using hSemD I x
        exact Satisfies.or_iff_or.trans (or_congr hC hD)
      · simp only [normalize, ite_true, conceptSize]
        omega
    | false =>
      refine ⟨.conj hNNFC hNNFD, fun I x => ?_, ?_⟩
      · have hC : Satisfies I.modal x (normalize p false C).1 ↔ ¬ Satisfies I.modal x C := by
          simpa using hSemC I x
        have hD : Satisfies I.modal x (normalize p false D).1 ↔ ¬ Satisfies I.modal x D := by
          simpa using hSemD I x
        exact Satisfies.and_iff_and.trans ((and_congr hC hD).trans not_or.symm)
      · simp only [normalize, Bool.false_eq_true, ite_false, conceptSize]
        omega
  | triangle r Cs ih =>
    intro b
    obtain ⟨hNNF, hSem, hCost⟩ := ih PUnit.unit b
    have hTri :
        ∀ (I : Interpretation.{u, v, 0, d} ConceptName Role Empty) (x : I.Domain),
          Satisfies I.modal x (.triangle r Cs) ↔
            ∃ y, I.modal.toFrame.diagonal r x y ∧ Satisfies I.modal y (Cs PUnit.unit) := by
      intro I x
      rw [show (.triangle r Cs : Concept ConceptName Role) = dynDiamond r (Cs PUnit.unit) from
        Proposition.unary_triangle_eq_dynDiamond Cs]
      exact Satisfies.dynDiamond_iff_exists
    cases b with
    | true =>
      refine ⟨.existsRole r hNNF, fun I x => ?_, ?_⟩
      · refine Satisfies.dynDiamond_iff_exists.trans ?_
        refine (exists_congr fun y => ?_).trans (hTri I x).symm
        have hy : Satisfies I.modal y (normalize p true (Cs PUnit.unit)).1 ↔
            Satisfies I.modal y (Cs PUnit.unit) := by
          simpa using hSem I y
        exact and_congr_right fun _ => hy
      · simp only [normalize, ite_true, conceptSize]
        omega
    | false =>
      refine ⟨.forallRole r hNNF, fun I x => ?_, ?_⟩
      · refine Satisfies.dynBox_iff_forall.trans ?_
        rw [hTri I x]
        push Not
        refine forall_congr' fun y => imp_congr_right fun _ => ?_
        have hy : Satisfies I.modal y (normalize p false (Cs PUnit.unit)).1 ↔
            ¬ Satisfies I.modal y (Cs PUnit.unit) := by
          simpa using hSem I y
        exact hy
      · simp only [normalize, Bool.false_eq_true, ite_false, conceptSize]
        omega

private theorem normalizationCorrect {ConceptName : Type u} {Role : Type v} (p : ConceptName) :
    NormalizationCorrect.{u, v, d} (Role := Role) p := by
  intro C
  obtain ⟨hNNF, hSem, hCost⟩ := normalize_spec.{u, v, d} p C true
  exact ⟨hNNF, fun I x => by simpa using hSem I x, hCost⟩

end Normalization

/-! ### Part 2: NNF inversion and preservation -/

section NNF

private theorem dynDiamond_inj {ConceptName : Type u} {Role : Type v}
    {r₁ r₂ : Role} {C₁ C₂ : Concept ConceptName Role}
    (h : dynDiamond r₁ C₁ = dynDiamond r₂ C₂) : r₁ = r₂ ∧ C₁ = C₂ := by
  change Proposition.triangle (τ := PFunctor.linear.{v, 0} Role) r₁
      (PFunctor.const (P := PFunctor.linear.{v, 0} Role) r₁ C₁) =
    Proposition.triangle (τ := PFunctor.linear.{v, 0} Role) r₂
      (PFunctor.const (P := PFunctor.linear.{v, 0} Role) r₂ C₂) at h
  injection h with hr hCs
  subst hr
  refine ⟨rfl, ?_⟩
  exact congrFun hCs PUnit.unit

private theorem dynBox_inj {ConceptName : Type u} {Role : Type v}
    {r₁ r₂ : Role} {C₁ C₂ : Concept ConceptName Role}
    (h : dynBox r₁ C₁ = dynBox r₂ C₂) : r₁ = r₂ ∧ C₁ = C₂ := by
  change Proposition.not
      (Proposition.triangle (τ := PFunctor.linear.{v, 0} Role) r₁
        (PropositionMap.not (PFunctor.const (P := PFunctor.linear.{v, 0} Role) r₁ C₁))) =
    Proposition.not
      (Proposition.triangle (τ := PFunctor.linear.{v, 0} Role) r₂
        (PropositionMap.not (PFunctor.const (P := PFunctor.linear.{v, 0} Role) r₂ C₂))) at h
  injection h with h1
  injection h1 with hr hCs
  subst hr
  refine ⟨rfl, ?_⟩
  have hnot := congrFun hCs PUnit.unit
  change Proposition.not C₁ = Proposition.not C₂ at hnot
  injection hnot

private theorem isNNF_and_inv {ConceptName : Type u} {Role : Type v}
    {C D : Concept ConceptName Role} (h : IsNNF ConceptName Role (C.and D)) :
    IsNNF ConceptName Role C ∧ IsNNF ConceptName Role D := by
  cases h with
  | conj hC hD => exact ⟨hC, hD⟩

private theorem isNNF_or_inv {ConceptName : Type u} {Role : Type v}
    {C D : Concept ConceptName Role} (h : IsNNF ConceptName Role (C.or D)) :
    IsNNF ConceptName Role C ∧ IsNNF ConceptName Role D := by
  cases h with
  | disj hC hD => exact ⟨hC, hD⟩

private theorem isNNF_dynDiamond_inv {ConceptName : Type u} {Role : Type v}
    {r : Role} {C : Concept ConceptName Role}
    (h : IsNNF ConceptName Role (dynDiamond r C)) :
    IsNNF ConceptName Role C := by
  generalize hE : dynDiamond r C = E at h
  cases h with
  | atom _ => cases hE
  | negAtom _ => cases hE
  | conj _ _ => cases hE
  | disj _ _ => cases hE
  | existsRole r' hC' =>
    obtain ⟨_, hEq⟩ := dynDiamond_inj hE
    exact hEq ▸ hC'
  | forallRole _ _ => cases hE

private theorem isNNF_dynBox_inv {ConceptName : Type u} {Role : Type v}
    {r : Role} {C : Concept ConceptName Role}
    (h : IsNNF ConceptName Role (dynBox r C)) :
    IsNNF ConceptName Role C := by
  generalize hE : dynBox r C = E at h
  cases h with
  | atom _ => cases hE
  | negAtom _ => cases hE
  | conj _ _ => cases hE
  | disj _ _ => cases hE
  | existsRole _ _ => cases hE
  | forallRole r' hC' =>
    obtain ⟨_, hEq⟩ := dynBox_inj hE
    exact hEq ▸ hC'

private theorem nnfBox_of_expansion {ConceptName : Type u} {Role : Type v}
    {A : ABox ConceptName Role ℕ} {Bs : List (ABox ConceptName Role ℕ)}
    (hA : NNFBox A) (hExp : Expansion ConceptName Role A Bs) :
    ∀ B ∈ Bs, NNFBox B := by
  cases hExp with
  | conj h _ =>
    obtain ⟨hC, hD⟩ := isNNF_and_inv (hA _ _ h)
    intro B hB E z hEz
    simp only [List.mem_singleton] at hB
    subst hB
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hEz
    rcases hEz with h1 | h2 | h3
    · cases h1; exact hC
    · cases h2; exact hD
    · exact hA E z h3
  | disj h _ _ =>
    obtain ⟨hC, hD⟩ := isNNF_or_inv (hA _ _ h)
    intro B hB E z hEz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · rcases List.mem_cons.mp hEz with h1 | h2
      · cases h1; exact hC
      · exact hA E z h2
    · rcases List.mem_cons.mp hEz with h1 | h2
      · cases h1; exact hD
      · exact hA E z h2
  | existsRole h _ _ =>
    have hC := isNNF_dynDiamond_inv (hA _ _ h)
    intro B hB E z hEz
    simp only [List.mem_singleton] at hB
    subst hB
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hEz
    rcases hEz with h1 | h2 | h3
    · cases h1; exact hC
    · cases h2
    · exact hA E z h3
  | forallRole h _ _ =>
    have hC := isNNF_dynBox_inv (hA _ _ h)
    intro B hB E z hEz
    simp only [List.mem_singleton] at hB
    subst hB
    rcases List.mem_cons.mp hEz with h1 | h2
    · cases h1; exact hC
    · exact hA E z h2

private theorem nnfBranches_of_step {ConceptName : Type u} {Role : Type v}
    {S T : Branches ConceptName Role} (hS : NNFBranches S) (hStep : Step S T) :
    NNFBranches T := by
  classical
  rcases hStep with ⟨A, hA, Bs, hExp, rfl⟩
  intro B hB
  simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hB
  rcases hB with ⟨_, hBS⟩ | hBBs
  · exact hS B hBS
  · exact nnfBox_of_expansion (hS A hA) hExp B hBBs

private theorem nnfBranches_of_reflTransGen {ConceptName : Type u} {Role : Type v}
    {S T : Branches ConceptName Role} (hS : NNFBranches S)
    (h : Relation.ReflTransGen Step S T) : NNFBranches T := by
  induction h with
  | refl => exact hS
  | tail _ hStep ih => exact nnfBranches_of_step ih hStep

end NNF

/-! ### Part 3: Termination -/

section Termination

private theorem conceptSize_pos {ConceptName : Type u} {Role : Type v}
    (C : Concept ConceptName Role) : 1 ≤ conceptSize C := by
  cases C <;> simp [conceptSize]

private theorem conceptSize_and {ConceptName : Type u} {Role : Type v}
    (C D : Concept ConceptName Role) :
    conceptSize (C.and D) = conceptSize C + conceptSize D + 4 := by
  change conceptSize (.not (.or (.not C) (.not D))) = _
  simp [conceptSize]
  omega

private theorem conceptSize_dynDiamond {ConceptName : Type u} {Role : Type v}
    (r : Role) (C : Concept ConceptName Role) :
    conceptSize (dynDiamond r C) = conceptSize C + 1 := rfl

private theorem conceptSize_dynBox {ConceptName : Type u} {Role : Type v}
    (r : Role) (C : Concept ConceptName Role) :
    conceptSize (dynBox r C) = conceptSize C + 3 := rfl

private def assertionIndivs {ConceptName : Type u} {Role : Type v} :
    Assertion ConceptName Role ℕ → Finset ℕ
  | .concept _ x => {x}
  | .role _ x y => {x, y}

private def indivs {ConceptName : Type u} {Role : Type v}
    (A : ABox ConceptName Role ℕ) : Finset ℕ :=
  A.foldr (fun α s => assertionIndivs α ∪ s) ∅

private theorem mem_indivs {ConceptName : Type u} {Role : Type v}
    {A : ABox ConceptName Role ℕ} {z : ℕ} :
    z ∈ indivs A ↔ ∃ α ∈ A, z ∈ assertionIndivs α := by
  induction A with
  | nil => simp [indivs]
  | cons α rest ih =>
    change z ∈ assertionIndivs α ∪ indivs rest ↔ _
    rw [Finset.mem_union, ih]
    constructor
    · rintro (h | ⟨β, hβ, hz⟩)
      · exact ⟨α, List.mem_cons_self, h⟩
      · exact ⟨β, List.mem_cons_of_mem _ hβ, hz⟩
    · rintro ⟨β, hβ, hz⟩
      rcases List.mem_cons.mp hβ with rfl | hβ'
      · exact Or.inl hz
      · exact Or.inr ⟨β, hβ', hz⟩

private theorem mem_indivs_of_concept {ConceptName : Type u} {Role : Type v}
    {A : ABox ConceptName Role ℕ} {C : Concept ConceptName Role} {x : ℕ}
    (h : Assertion.concept C x ∈ A) : x ∈ indivs A :=
  mem_indivs.mpr ⟨.concept C x, h, by simp [assertionIndivs]⟩

private theorem mem_indivs_of_role_right {ConceptName : Type u} {Role : Type v}
    {A : ABox ConceptName Role ℕ} {r : Role} {x y : ℕ}
    (h : Assertion.role r x y ∈ A) : y ∈ indivs A :=
  mem_indivs.mpr ⟨.role r x y, h, by simp [assertionIndivs]⟩

private theorem fresh_iff_not_mem_indivs {ConceptName : Type u} {Role : Type v}
    {y : ℕ} {A : ABox ConceptName Role ℕ} :
    Fresh y A ↔ y ∉ indivs A := by
  rw [mem_indivs]
  constructor
  · rintro hFresh ⟨α, hα, hy⟩
    have h := hFresh α hα
    cases α with
    | concept C x =>
      simp only [assertionIndivs, Finset.mem_singleton] at hy
      exact h hy
    | role r x z =>
      simp only [assertionIndivs, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact h.1 rfl
      · exact h.2 rfl
  · intro hNot α hα
    cases α with
    | concept C x =>
      intro heq
      exact hNot ⟨.concept C x, hα, by simp [assertionIndivs, heq]⟩
    | role r x z =>
      exact ⟨fun heq => hNot ⟨.role r x z, hα, by simp [assertionIndivs, heq]⟩,
        fun heq => hNot ⟨.role r x z, hα, by simp [assertionIndivs, heq]⟩⟩

private theorem indivs_subset_of_subset {ConceptName : Type u} {Role : Type v}
    {A B : ABox ConceptName Role ℕ} (h : ∀ α ∈ A, α ∈ B) :
    indivs A ⊆ indivs B := by
  intro z hz
  obtain ⟨α, hα, hzα⟩ := mem_indivs.mp hz
  exact mem_indivs.mpr ⟨α, h α hα, hzα⟩

private def SingleStep {ConceptName : Type u} {Role : Type v}
    (A B : ABox ConceptName Role ℕ) : Prop :=
  ∃ Bs, Expansion ConceptName Role A Bs ∧ B ∈ Bs

private theorem expansion_subset {ConceptName : Type u} {Role : Type v}
    {A : ABox ConceptName Role ℕ} {Bs : List (ABox ConceptName Role ℕ)}
    (hExp : Expansion ConceptName Role A Bs) {B : ABox ConceptName Role ℕ} (hB : B ∈ Bs) :
    ∀ α ∈ A, α ∈ B := by
  cases hExp with
  | conj _ _ =>
    simp only [List.mem_singleton] at hB
    subst hB
    intro α hα
    simp [hα]
  | disj _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl <;> intro α hα <;> simp [hα]
  | existsRole _ _ _ =>
    simp only [List.mem_singleton] at hB
    subst hB
    intro α hα
    simp [hα]
  | forallRole _ _ _ =>
    simp only [List.mem_singleton] at hB
    subst hB
    intro α hα
    simp [hα]

private theorem expansion_exists_new {ConceptName : Type u} {Role : Type v}
    {A : ABox ConceptName Role ℕ} {Bs : List (ABox ConceptName Role ℕ)}
    (hExp : Expansion ConceptName Role A Bs) {B : ABox ConceptName Role ℕ} (hB : B ∈ Bs) :
    ∃ α ∈ B, α ∉ A := by
  cases hExp with
  | @conj C D x _ missing =>
    simp only [List.mem_singleton] at hB
    subst hB
    by_cases hC : Assertion.concept C x ∈ A
    · exact ⟨.concept D x, by simp, fun hD => missing ⟨hC, hD⟩⟩
    · exact ⟨.concept C x, by simp, hC⟩
  | @disj C D x _ missingC missingD =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact ⟨.concept C x, by simp, missingC⟩
    · exact ⟨.concept D x, by simp, missingD⟩
  | @existsRole C r x y _ _ fresh =>
    simp only [List.mem_singleton] at hB
    subst hB
    exact ⟨.concept C y, by simp, fun hmem => fresh _ hmem rfl⟩
  | @forallRole C r x y _ _ missing =>
    simp only [List.mem_singleton] at hB
    subst hB
    exact ⟨.concept C y, by simp, missing⟩

noncomputable section ClassicalTermination

open Classical in
private noncomputable def subconcepts {ConceptName : Type u} {Role : Type v} :
    Concept ConceptName Role → Finset (Concept ConceptName Role)
  | .atom q => { .atom q }
  | .false => { .false }
  | .not C => insert (.not C) (subconcepts C)
  | .or C D => insert (.or C D) (subconcepts C ∪ subconcepts D)
  | .triangle r Cs => insert (.triangle r Cs) (subconcepts (Cs PUnit.unit))

private theorem mem_subconcepts_self {ConceptName : Type u} {Role : Type v}
    (C : Concept ConceptName Role) : C ∈ subconcepts C := by
  cases C <;> simp [subconcepts]

private theorem subconcepts_trans {ConceptName : Type u} {Role : Type v}
    {C E : Concept ConceptName Role} (hE : E ∈ subconcepts C) :
    subconcepts E ⊆ subconcepts C := by
  classical
  induction C with
  | atom q =>
    simp only [subconcepts, Finset.mem_singleton] at hE
    subst hE
    exact Finset.Subset.rfl
  | false =>
    simp only [subconcepts, Finset.mem_singleton] at hE
    subst hE
    exact Finset.Subset.rfl
  | not C ih =>
    simp only [subconcepts, Finset.mem_insert] at hE
    rcases hE with rfl | hE
    · exact Finset.Subset.rfl
    · exact (ih hE).trans (Finset.subset_insert _ _)
  | or C D ihC ihD =>
    simp only [subconcepts, Finset.mem_insert, Finset.mem_union] at hE
    rcases hE with rfl | hC | hD
    · exact Finset.Subset.rfl
    · exact (ihC hC).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihD hD).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | triangle r Cs ih =>
    simp only [subconcepts, Finset.mem_insert] at hE
    rcases hE with rfl | hC
    · exact Finset.Subset.rfl
    · exact (ih PUnit.unit hC).trans (Finset.subset_insert _ _)

private theorem mem_subconcepts_and_left {ConceptName : Type u} {Role : Type v}
    (C D : Concept ConceptName Role) : C ∈ subconcepts (C.and D) := by
  have h1 : C ∈ subconcepts (.not C) := by
    simp [subconcepts, mem_subconcepts_self]
  have h2 : (.not C) ∈ subconcepts (.or (.not C) (.not D)) := by
    simp [subconcepts]
  have h3 : (.or (.not C) (.not D)) ∈ subconcepts (C.and D) := by
    change (.or (.not C) (.not D)) ∈ subconcepts (.not (.or (.not C) (.not D)))
    simp [subconcepts]
  exact subconcepts_trans h3 (subconcepts_trans h2 h1)

private theorem mem_subconcepts_and_right {ConceptName : Type u} {Role : Type v}
    (C D : Concept ConceptName Role) : D ∈ subconcepts (C.and D) := by
  have h1 : D ∈ subconcepts (.not D) := by
    simp [subconcepts, mem_subconcepts_self]
  have h2 : (.not D) ∈ subconcepts (.or (.not C) (.not D)) := by
    simp [subconcepts]
  have h3 : (.or (.not C) (.not D)) ∈ subconcepts (C.and D) := by
    change (.or (.not C) (.not D)) ∈ subconcepts (.not (.or (.not C) (.not D)))
    simp [subconcepts]
  exact subconcepts_trans h3 (subconcepts_trans h2 h1)

private theorem mem_subconcepts_or_left {ConceptName : Type u} {Role : Type v}
    (C D : Concept ConceptName Role) : C ∈ subconcepts (C.or D) := by
  simp [subconcepts, mem_subconcepts_self]

private theorem mem_subconcepts_or_right {ConceptName : Type u} {Role : Type v}
    (C D : Concept ConceptName Role) : D ∈ subconcepts (C.or D) := by
  simp [subconcepts, mem_subconcepts_self]

private theorem mem_subconcepts_dynDiamond {ConceptName : Type u} {Role : Type v}
    (r : Role) (C : Concept ConceptName Role) : C ∈ subconcepts (dynDiamond r C) := by
  change C ∈ subconcepts (.triangle r (PFunctor.const (P := PFunctor.linear.{v, 0} Role) r C))
  simp [subconcepts, mem_subconcepts_self]

private theorem mem_subconcepts_dynBox {ConceptName : Type u} {Role : Type v}
    (r : Role) (C : Concept ConceptName Role) : C ∈ subconcepts (dynBox r C) := by
  classical
  have h1 : C ∈ subconcepts (.not C) := by
    simp [subconcepts, mem_subconcepts_self]
  have h2 : (.not C) ∈
      subconcepts (.triangle r
        (PropositionMap.not (PFunctor.const (P := PFunctor.linear.{v, 0} Role) r C))) := by
    rw [subconcepts]
    exact Finset.mem_insert_of_mem (mem_subconcepts_self (.not C))
  have h3 : (.triangle r
        (PropositionMap.not (PFunctor.const (P := PFunctor.linear.{v, 0} Role) r C))) ∈
      subconcepts (dynBox r C) := by
    change _ ∈ subconcepts (.not (.triangle r
      (PropositionMap.not (PFunctor.const (P := PFunctor.linear.{v, 0} Role) r C))))
    simp [subconcepts]
  exact subconcepts_trans h3 (subconcepts_trans h2 h1)

open Classical in
private noncomputable def aboxSubconcepts {ConceptName : Type u} {Role : Type v}
    (A : ABox ConceptName Role ℕ) : Finset (Concept ConceptName Role) :=
  A.toFinset.biUnion fun α =>
    match α with
    | .concept C _ => subconcepts C
    | .role _ _ _ => ∅

private theorem aboxSubconcepts_closed {ConceptName : Type u} {Role : Type v}
    {A : ABox ConceptName Role ℕ} {C E : Concept ConceptName Role}
    (hC : C ∈ aboxSubconcepts A) (hE : E ∈ subconcepts C) : E ∈ aboxSubconcepts A := by
  classical
  simp only [aboxSubconcepts, Finset.mem_biUnion, List.mem_toFinset] at hC ⊢
  obtain ⟨α, hα, hCα⟩ := hC
  refine ⟨α, hα, ?_⟩
  cases α with
  | concept D x => exact subconcepts_trans hCα hE
  | role r x y => cases hCα

private noncomputable def maxConceptSize {ConceptName : Type u} {Role : Type v}
    (Sub : Finset (Concept ConceptName Role)) : ℕ :=
  Sub.sup conceptSize

private theorem conceptSize_le_maxConceptSize {ConceptName : Type u} {Role : Type v}
    {Sub : Finset (Concept ConceptName Role)} {C : Concept ConceptName Role}
    (hC : C ∈ Sub) : conceptSize C ≤ maxConceptSize Sub :=
  Finset.le_sup (f := conceptSize) hC

open Classical in
private noncomputable def roleAssertions {ConceptName : Type u} {Role : Type v}
    (A : ABox ConceptName Role ℕ) : Finset (Assertion ConceptName Role ℕ) :=
  A.toFinset.filter fun α => match α with | .role _ _ _ => true | .concept _ _ => false

/-- Invariant data witnessing bounded depth, parent and existential witness across single-ABox
expansions from an initial ABox `A₀`. -/
private structure ReachInv {ConceptName : Type u} {Role : Type v}
    (V₀ : Finset ℕ) (Sub : Finset (Concept ConceptName Role)) (K : ℕ)
    (E₀ : Finset (Assertion ConceptName Role ℕ)) (A : ABox ConceptName Role ℕ) where
  depth : ℕ → ℕ
  par : ℕ → ℕ
  wit : ℕ → Concept ConceptName Role
  init_sub : V₀ ⊆ indivs A
  depth_init : ∀ x ∈ V₀, depth x = 0
  created_spec : ∀ y ∈ indivs A, y ∉ V₀ →
    depth y = depth (par y) + 1 ∧
    par y ∈ indivs A ∧
    wit y ∈ Sub ∧
    ∃ r C, wit y = dynDiamond r C ∧
      Assertion.concept (dynDiamond r C) (par y) ∈ A ∧
      Assertion.concept C y ∈ A ∧
      Assertion.role r (par y) y ∈ A
  created_inj : ∀ y₁ ∈ indivs A, y₁ ∉ V₀ → ∀ y₂ ∈ indivs A, y₂ ∉ V₀ →
    par y₁ = par y₂ → wit y₁ = wit y₂ → y₁ = y₂
  concept_bound : ∀ C x, Assertion.concept C x ∈ A → C ∈ Sub ∧ conceptSize C + depth x ≤ K
  role_spec : ∀ r x y, Assertion.role r x y ∈ A →
    (Assertion.role r x y ∈ E₀ ∧ y ∈ V₀) ∨
      (y ∉ V₀ ∧ par y = x ∧ ∃ C, wit y = dynDiamond r C)

private noncomputable def reachInv_init {ConceptName : Type u} {Role : Type v}
    (A₀ : ABox ConceptName Role ℕ) :
    ReachInv (indivs A₀) (aboxSubconcepts A₀) (maxConceptSize (aboxSubconcepts A₀))
      (roleAssertions A₀) A₀ where
  depth := fun _ => 0
  par := fun _ => 0
  wit := fun _ => .false
  init_sub := Finset.Subset.rfl
  depth_init := fun _ _ => rfl
  created_spec := fun _ hy hnot => (hnot hy).elim
  created_inj := fun _ hy hnot => (hnot hy).elim
  concept_bound := fun C x hCx => by
    classical
    have hSub : C ∈ aboxSubconcepts A₀ := by
      simp only [aboxSubconcepts, Finset.mem_biUnion, List.mem_toFinset]
      exact ⟨.concept C x, hCx, mem_subconcepts_self C⟩
    exact ⟨hSub, by simpa using conceptSize_le_maxConceptSize hSub⟩
  role_spec := fun r x y hrxy => by
    classical
    left
    refine ⟨?_, mem_indivs_of_role_right hrxy⟩
    simp [roleAssertions, hrxy]

private theorem indivs_cons_concept_of_mem {ConceptName : Type u} {Role : Type v}
    {A : ABox ConceptName Role ℕ} {C : Concept ConceptName Role} {x : ℕ}
    (hx : x ∈ indivs A) : indivs (.concept C x :: A) = indivs A := by
  ext z
  simp only [mem_indivs, List.mem_cons]
  constructor
  · rintro ⟨α, rfl | hα, hz⟩
    · simp only [assertionIndivs, Finset.mem_singleton] at hz
      subst hz
      exact mem_indivs.mp hx
    · exact ⟨α, hα, hz⟩
  · rintro ⟨α, hα, hz⟩
    exact ⟨α, Or.inr hα, hz⟩

private def reachInv_add_concept {ConceptName : Type u} {Role : Type v}
    {V₀ : Finset ℕ} {Sub : Finset (Concept ConceptName Role)} {K : ℕ}
    {E₀ : Finset (Assertion ConceptName Role ℕ)} {A : ABox ConceptName Role ℕ}
    (hInv : ReachInv V₀ Sub K E₀ A) {C : Concept ConceptName Role} {x : ℕ}
    (hx : x ∈ indivs A) (hSub : C ∈ Sub) (hSize : conceptSize C + hInv.depth x ≤ K) :
    ReachInv V₀ Sub K E₀ (.concept C x :: A) where
  depth := hInv.depth
  par := hInv.par
  wit := hInv.wit
  init_sub := indivs_cons_concept_of_mem hx ▸ hInv.init_sub
  depth_init := hInv.depth_init
  created_spec := fun y hy hyV => by
    rw [indivs_cons_concept_of_mem hx] at hy ⊢
    obtain ⟨hd, hp, hw, r, E, hwe, h1, h2, h3⟩ := hInv.created_spec y hy hyV
    exact ⟨hd, hp, hw, r, E, hwe, List.mem_cons_of_mem _ h1,
      List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3⟩
  created_inj := fun y₁ hy₁ hy₁V y₂ hy₂ hy₂V =>
    hInv.created_inj y₁ (indivs_cons_concept_of_mem hx ▸ hy₁) hy₁V
      y₂ (indivs_cons_concept_of_mem hx ▸ hy₂) hy₂V
  concept_bound := fun E z hEz => by
    rcases List.mem_cons.mp hEz with h1 | h2
    · cases h1; exact ⟨hSub, hSize⟩
    · exact hInv.concept_bound E z h2
  role_spec := fun r z₁ z₂ hr => by
    rcases List.mem_cons.mp hr with h1 | h2
    · cases h1
    · exact hInv.role_spec r z₁ z₂ h2

private theorem reachInv_step {ConceptName : Type u} {Role : Type v}
    {A₀ A B : ABox ConceptName Role ℕ}
    (hInv : ReachInv (indivs A₀) (aboxSubconcepts A₀) (maxConceptSize (aboxSubconcepts A₀))
      (roleAssertions A₀) A)
    (hStep : SingleStep A B) :
    Nonempty (ReachInv (indivs A₀) (aboxSubconcepts A₀) (maxConceptSize (aboxSubconcepts A₀))
      (roleAssertions A₀) B) := by
  classical
  set V₀ := indivs A₀
  set Sub := aboxSubconcepts A₀
  set K := maxConceptSize Sub
  set E₀ := roleAssertions A₀
  rcases hStep with ⟨Bs, hExp, hB⟩
  have hSubAB : ∀ α ∈ A, α ∈ B := expansion_subset hExp hB
  cases hExp with
  | @conj C D x hCD _ =>
    simp only [List.mem_singleton] at hB
    subst hB
    have hxA : x ∈ indivs A := mem_indivs_of_concept hCD
    obtain ⟨hCDSub, hCDSize⟩ := hInv.concept_bound _ _ hCD
    have hDSize : conceptSize D + hInv.depth x ≤ K := by
      have := conceptSize_and C D; omega
    have hCSize : conceptSize C + hInv.depth x ≤ K := by
      have := conceptSize_and C D; omega
    let hInv1 := reachInv_add_concept hInv hxA
      (aboxSubconcepts_closed hCDSub (mem_subconcepts_and_right C D)) hDSize
    exact ⟨reachInv_add_concept hInv1
      (indivs_subset_of_subset (fun _ h => List.mem_cons_of_mem _ h) hxA)
      (aboxSubconcepts_closed hCDSub (mem_subconcepts_and_left C D)) hCSize⟩
  | @disj C D x hCD _ _ =>
    have hxA : x ∈ indivs A := mem_indivs_of_concept hCD
    obtain ⟨hCDSub, hCDSize⟩ := hInv.concept_bound _ _ hCD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · have hCSize : conceptSize C + hInv.depth x ≤ K := by
        have := conceptSize_pos D
        simp only [conceptSize] at hCDSize
        omega
      exact ⟨reachInv_add_concept hInv hxA
        (aboxSubconcepts_closed hCDSub (mem_subconcepts_or_left C D)) hCSize⟩
    · have hDSize : conceptSize D + hInv.depth x ≤ K := by
        have := conceptSize_pos C
        simp only [conceptSize] at hCDSize
        omega
      exact ⟨reachInv_add_concept hInv hxA
        (aboxSubconcepts_closed hCDSub (mem_subconcepts_or_right C D)) hDSize⟩
  | @existsRole C r x y hEx missing fresh =>
    simp only [List.mem_singleton] at hB
    subst hB
    have hxA : x ∈ indivs A := mem_indivs_of_concept hEx
    have hyNotA : y ∉ indivs A := fresh_iff_not_mem_indivs.mp fresh
    have hyNotV : y ∉ V₀ := fun h => hyNotA (hInv.init_sub h)
    have hxy : x ≠ y := fun h => hyNotA (h ▸ hxA)
    have hIndivEq : indivs ([.concept C y, .role r x y] ++ A) = insert y (indivs A) := by
      ext z
      simp only [mem_indivs, List.cons_append, List.nil_append, List.mem_cons, Finset.mem_insert]
      constructor
      · rintro ⟨α, rfl | rfl | hα, hz⟩
        · simp only [assertionIndivs, Finset.mem_singleton] at hz
          exact Or.inl hz
        · simp only [assertionIndivs, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Or.inr (mem_indivs.mp hxA)
          · exact Or.inl rfl
        · exact Or.inr ⟨α, hα, hz⟩
      · rintro (hEq | ⟨α, hα, hz⟩)
        · subst hEq
          exact ⟨.concept C z, Or.inl rfl, by simp [assertionIndivs]⟩
        · exact ⟨α, Or.inr (Or.inr hα), hz⟩
    obtain ⟨hExSub, hExSize⟩ := hInv.concept_bound _ _ hEx
    let d' : ℕ → ℕ := Function.update hInv.depth y (hInv.depth x + 1)
    let par' : ℕ → ℕ := Function.update hInv.par y x
    let wit' : ℕ → Concept ConceptName Role := Function.update hInv.wit y (dynDiamond r C)
    exact
      ⟨{ depth := d'
         par := par'
         wit := wit'
         init_sub := hInv.init_sub.trans (indivs_subset_of_subset hSubAB)
         depth_init := fun z hz => by
           have hzy : z ≠ y := fun h => hyNotV (h ▸ hz)
           simp only [d', Function.update_of_ne hzy]
           exact hInv.depth_init z hz
         created_spec := fun z hz hzV => by
           rw [hIndivEq, Finset.mem_insert] at hz
           rcases hz with hEq | hzA
           · subst hEq
             simp only [d', par', wit', Function.update_self, Function.update_of_ne hxy]
             exact ⟨trivial, hIndivEq ▸ Finset.mem_insert_of_mem hxA, hExSub, r, C, rfl,
               hSubAB _ hEx, by simp, by simp⟩
           · have hzy : z ≠ y := fun h => hyNotA (h ▸ hzA)
             obtain ⟨hd, hp, hw, r', E', hwe, h1, h2, h3⟩ := hInv.created_spec z hzA hzV
             have hpy : hInv.par z ≠ y := fun h => hyNotA (h ▸ hp)
             simp only [d', par', wit', Function.update_of_ne hzy, Function.update_of_ne hpy]
             exact ⟨hd, hIndivEq ▸ Finset.mem_insert_of_mem hp, hw, r', E', hwe,
               hSubAB _ h1, hSubAB _ h2, hSubAB _ h3⟩
         created_inj := fun y₁ hy₁ hy₁V y₂ hy₂ hy₂V hpar hwit => by
           rw [hIndivEq, Finset.mem_insert] at hy₁ hy₂
           rcases hy₁ with hEq₁ | hy₁A <;> rcases hy₂ with hEq₂ | hy₂A
           · exact hEq₁.trans hEq₂.symm
           · exfalso
             have hy₂ne : y₂ ≠ y := fun h => hyNotA (h ▸ hy₂A)
             rw [hEq₁] at hpar hwit
             simp only [par', Function.update_self, Function.update_of_ne hy₂ne] at hpar
             simp only [wit', Function.update_self, Function.update_of_ne hy₂ne] at hwit
             obtain ⟨_, _, _, r', C', hwe, _, hCy₂, hrx⟩ := hInv.created_spec y₂ hy₂A hy₂V
             rw [hwe] at hwit
             obtain ⟨hrEq, hCEq⟩ := dynDiamond_inj hwit
             subst hrEq; subst hCEq
             exact missing ⟨y₂, hCy₂, hpar ▸ hrx⟩
           · exfalso
             have hy₁ne : y₁ ≠ y := fun h => hyNotA (h ▸ hy₁A)
             rw [hEq₂] at hpar hwit
             simp only [par', Function.update_self, Function.update_of_ne hy₁ne] at hpar
             simp only [wit', Function.update_self, Function.update_of_ne hy₁ne] at hwit
             obtain ⟨_, _, _, r', C', hwe, _, hCy₁, hrx⟩ := hInv.created_spec y₁ hy₁A hy₁V
             rw [hwe] at hwit
             obtain ⟨hrEq, hCEq⟩ := dynDiamond_inj hwit.symm
             subst hrEq; subst hCEq
             exact missing ⟨y₁, hCy₁, hpar.symm ▸ hrx⟩
           · have hy₁ne : y₁ ≠ y := fun h => hyNotA (h ▸ hy₁A)
             have hy₂ne : y₂ ≠ y := fun h => hyNotA (h ▸ hy₂A)
             simp only [par', Function.update_of_ne hy₁ne, Function.update_of_ne hy₂ne] at hpar
             simp only [wit', Function.update_of_ne hy₁ne, Function.update_of_ne hy₂ne] at hwit
             exact hInv.created_inj y₁ hy₁A hy₁V y₂ hy₂A hy₂V hpar hwit
         concept_bound := fun E z hEz => by
           simp only [List.cons_append, List.nil_append, List.mem_cons] at hEz
           rcases hEz with h1 | h2 | h3
           · cases h1
             refine ⟨aboxSubconcepts_closed hExSub (mem_subconcepts_dynDiamond r C), ?_⟩
             simp only [d', Function.update_self]
             rw [conceptSize_dynDiamond] at hExSize
             omega
           · cases h2
           · have hzA : z ∈ indivs A := mem_indivs_of_concept h3
             have hzy : z ≠ y := fun h => hyNotA (h ▸ hzA)
             simp only [d', Function.update_of_ne hzy]
             exact hInv.concept_bound E z h3
         role_spec := fun r' z₁ z₂ hr => by
           simp only [List.cons_append, List.nil_append, List.mem_cons] at hr
           rcases hr with h1 | h2 | h3
           · cases h1
           · cases h2
             right
             refine ⟨hyNotV, ?_, C, ?_⟩
             · simp only [par', Function.update_self]
             · simp only [wit', Function.update_self]
           · have hz₂A : z₂ ∈ indivs A := mem_indivs_of_role_right h3
             have hz₂y : z₂ ≠ y := fun h => hyNotA (h ▸ hz₂A)
             rcases hInv.role_spec r' z₁ z₂ h3 with hInit | ⟨hz₂V, hpar, E, hwe⟩
             · exact Or.inl hInit
             · right
               refine ⟨hz₂V, ?_, E, ?_⟩
               · simp only [par', Function.update_of_ne hz₂y, hpar]
               · simp only [wit', Function.update_of_ne hz₂y, hwe] }⟩
  | @forallRole C r x y hAll hEdge _ =>
    simp only [List.mem_singleton] at hB
    subst hB
    have hyA : y ∈ indivs A := mem_indivs_of_role_right hEdge
    obtain ⟨hAllSub, hAllSize⟩ := hInv.concept_bound _ _ hAll
    have hdy : hInv.depth y ≤ hInv.depth x + 1 := by
      rcases hInv.role_spec r x y hEdge with ⟨_, hyV⟩ | ⟨hyNotV, hpar, _⟩
      · rw [hInv.depth_init y hyV]
        exact Nat.zero_le _
      · obtain ⟨hd, _, _, _⟩ := hInv.created_spec y hyA hyNotV
        rw [hd, hpar]
    have hCSize : conceptSize C + hInv.depth y ≤ K := by
      rw [conceptSize_dynBox] at hAllSize
      omega
    exact ⟨reachInv_add_concept hInv hyA
      (aboxSubconcepts_closed hAllSub (mem_subconcepts_dynBox r C)) hCSize⟩

private def indivBound (v0 m K : ℕ) : ℕ :=
  (K + 1) * (v0 * (m + 1) ^ K)

private def assertionBound (v0 m K e0 : ℕ) : ℕ :=
  m * indivBound v0 m K + e0 + indivBound v0 m K

private theorem indivs_card_le_of_reachInv {ConceptName : Type u} {Role : Type v}
    {V₀ : Finset ℕ} {Sub : Finset (Concept ConceptName Role)} {K : ℕ}
    {E₀ : Finset (Assertion ConceptName Role ℕ)} {A : ABox ConceptName Role ℕ}
    (hInv : ReachInv V₀ Sub K E₀ A) :
    (indivs A).card ≤ indivBound V₀.card Sub.card K := by
  classical
  let level : ℕ → Finset ℕ := fun k => (indivs A).filter (fun z => hInv.depth z = k)
  have hlevel : ∀ k, (level k).card ≤ V₀.card * (Sub.card + 1) ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      refine Finset.card_le_card fun z hz => ?_
      simp only [level, Finset.mem_filter] at hz
      by_contra hzV
      obtain ⟨hd, _⟩ := hInv.created_spec z hz.1 hzV
      omega
    | succ k ih =>
      have hinj : (level (k + 1)).card ≤ (level k ×ˢ Sub).card := by
        refine Finset.card_le_card_of_injOn (fun z => (hInv.par z, hInv.wit z)) ?_ ?_
        · intro z hz
          simp only [Finset.mem_coe, level, Finset.mem_filter] at hz
          have hzV : z ∉ V₀ := fun hV => by
            have := hInv.depth_init z hV
            omega
          obtain ⟨hd, hp, hw, _⟩ := hInv.created_spec z hz.1 hzV
          simp only [Finset.mem_coe, Finset.mem_product, level, Finset.mem_filter]
          exact ⟨⟨hp, by omega⟩, hw⟩
        · intro z₁ hz₁ z₂ hz₂ heq
          simp only [Finset.mem_coe, level, Finset.mem_filter] at hz₁ hz₂
          have hz₁V : z₁ ∉ V₀ := fun hV => by
            have := hInv.depth_init z₁ hV; omega
          have hz₂V : z₂ ∉ V₀ := fun hV => by
            have := hInv.depth_init z₂ hV; omega
          simp only [Prod.mk.injEq] at heq
          exact hInv.created_inj z₁ hz₁.1 hz₁V z₂ hz₂.1 hz₂V heq.1 heq.2
      rw [Finset.card_product] at hinj
      calc
        (level (k + 1)).card ≤ (level k).card * Sub.card := hinj
        _ ≤ V₀.card * (Sub.card + 1) ^ k * (Sub.card + 1) :=
          Nat.mul_le_mul ih (Nat.le_succ _)
        _ = V₀.card * (Sub.card + 1) ^ (k + 1) := by rw [pow_succ, mul_assoc]
  have hcover : indivs A ⊆ (Finset.range (K + 1)).biUnion level := by
    intro z hz
    simp only [Finset.mem_biUnion, Finset.mem_range, level, Finset.mem_filter]
    refine ⟨hInv.depth z, ?_, hz, rfl⟩
    by_cases hzV : z ∈ V₀
    · rw [hInv.depth_init z hzV]
      exact Nat.succ_pos K
    · obtain ⟨_, _, _, _, C, _, _, hCz, _⟩ := hInv.created_spec z hz hzV
      obtain ⟨_, hbd⟩ := hInv.concept_bound C z hCz
      omega
  have hmul : ∀ k ∈ Finset.range (K + 1), (level k).card ≤ V₀.card * (Sub.card + 1) ^ K := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact (hlevel k).trans
      (Nat.mul_le_mul_left V₀.card (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.lt_succ_iff.mp hk)))
  calc
    (indivs A).card ≤ ((Finset.range (K + 1)).biUnion level).card := Finset.card_le_card hcover
    _ ≤ (Finset.range (K + 1)).card * (V₀.card * (Sub.card + 1) ^ K) :=
      Finset.card_biUnion_le_card_mul (Finset.range (K + 1)) level _ hmul
    _ = indivBound V₀.card Sub.card K := by rw [Finset.card_range]; rfl

open Classical in
private theorem card_toFinset_le_of_reachInv {ConceptName : Type u} {Role : Type v}
    {V₀ : Finset ℕ} {Sub : Finset (Concept ConceptName Role)} {K : ℕ}
    {E₀ : Finset (Assertion ConceptName Role ℕ)} {A : ABox ConceptName Role ℕ}
    (hInv : ReachInv V₀ Sub K E₀ A) :
    A.toFinset.card ≤ assertionBound V₀.card Sub.card K E₀.card := by
  let isConcept : Assertion ConceptName Role ℕ → Bool
    | .concept _ _ => true
    | .role _ _ _ => false
  let concepts := A.toFinset.filter (fun α => isConcept α = true)
  let roles := A.toFinset.filter (fun α => isConcept α = false)
  have hSplit : A.toFinset ⊆ concepts ∪ roles := by
    intro α hα
    cases h : isConcept α
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hα, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hα, h⟩)
  have hConceptsSub : concepts ⊆ (Sub ×ˢ indivs A).image (fun p => Assertion.concept p.1 p.2) := by
    intro α hα
    simp only [concepts, Finset.mem_filter, List.mem_toFinset] at hα
    cases α with
    | concept C x =>
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
      exact ⟨C, x, ⟨(hInv.concept_bound C x hα.1).1, mem_indivs_of_concept hα.1⟩, rfl⟩
    | role _ _ _ => simp [isConcept] at hα
  have hConceptsCard : concepts.card ≤ Sub.card * (indivs A).card := by
    calc
      concepts.card ≤ ((Sub ×ˢ indivs A).image (fun p => Assertion.concept p.1 p.2)).card :=
        Finset.card_le_card hConceptsSub
      _ ≤ (Sub ×ˢ indivs A).card := Finset.card_image_le
      _ = Sub.card * (indivs A).card := Finset.card_product _ _
  have hRolesSplit : roles ⊆ E₀ ∪ (roles \ E₀) := by
    intro α hα
    by_cases hE : α ∈ E₀
    · exact Finset.mem_union_left _ hE
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hα, hE⟩)
  let roleTarget : Assertion ConceptName Role ℕ → ℕ
    | .concept _ x => x
    | .role _ _ y => y
  have hNewRolesCard : (roles \ E₀).card ≤ (indivs A).card := by
    refine Finset.card_le_card_of_injOn roleTarget ?_ ?_
    · intro α hα
      simp only [Finset.mem_coe, roles, Finset.mem_sdiff, Finset.mem_filter,
        List.mem_toFinset] at hα
      cases α with
      | concept _ _ => simp [isConcept] at hα
      | role r x y => exact Finset.mem_coe.mpr (mem_indivs_of_role_right hα.1.1)
    · intro α₁ hα₁ α₂ hα₂ heq
      simp only [Finset.mem_coe, roles, Finset.mem_sdiff, Finset.mem_filter,
        List.mem_toFinset] at hα₁ hα₂
      cases α₁ with
      | concept _ _ => simp [isConcept] at hα₁
      | role r₁ x₁ y₁ =>
        cases α₂ with
        | concept _ _ => simp [isConcept] at hα₂
        | role r₂ x₂ y₂ =>
          simp only [roleTarget] at heq
          subst heq
          rcases hInv.role_spec r₁ x₁ y₁ hα₁.1.1 with ⟨hE, _⟩ | ⟨_, hpar₁, C₁, hw₁⟩
          · exact (hα₁.2 hE).elim
          rcases hInv.role_spec r₂ x₂ y₁ hα₂.1.1 with ⟨hE, _⟩ | ⟨_, hpar₂, C₂, hw₂⟩
          · exact (hα₂.2 hE).elim
          have hx : x₁ = x₂ := hpar₁.symm.trans hpar₂
          have hr : r₁ = r₂ := (dynDiamond_inj (hw₁.symm.trans hw₂)).1
          subst hx; subst hr; rfl
  have hRolesCard : roles.card ≤ E₀.card + (indivs A).card := by
    calc
      roles.card ≤ (E₀ ∪ (roles \ E₀)).card := Finset.card_le_card hRolesSplit
      _ ≤ E₀.card + (roles \ E₀).card := Finset.card_union_le _ _
      _ ≤ E₀.card + (indivs A).card := Nat.add_le_add_left hNewRolesCard _
  have hIndiv : (indivs A).card ≤ indivBound V₀.card Sub.card K := indivs_card_le_of_reachInv hInv
  calc
    A.toFinset.card ≤ (concepts ∪ roles).card := Finset.card_le_card hSplit
    _ ≤ concepts.card + roles.card := Finset.card_union_le _ _
    _ ≤ Sub.card * (indivs A).card + (E₀.card + (indivs A).card) :=
      Nat.add_le_add hConceptsCard hRolesCard
    _ ≤ Sub.card * indivBound V₀.card Sub.card K + (E₀.card + indivBound V₀.card Sub.card K) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hIndiv) (Nat.add_le_add_left hIndiv _)
    _ = assertionBound V₀.card Sub.card K E₀.card := by
      simp only [assertionBound]
      omega

open Classical in
private theorem card_lt_of_singleStep {ConceptName : Type u} {Role : Type v}
    {A B : ABox ConceptName Role ℕ} (h : SingleStep A B) :
    A.toFinset.card < B.toFinset.card := by
  rcases h with ⟨Bs, hExp, hB⟩
  have hSub : A.toFinset ⊆ B.toFinset := by
    intro α hα
    exact List.mem_toFinset.mpr (expansion_subset hExp hB α (List.mem_toFinset.mp hα))
  obtain ⟨α, hαB, hαNotA⟩ := expansion_exists_new hExp hB
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hSub, fun heq =>
      hαNotA (List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hαB))⟩)

private theorem acc_singleStep {ConceptName : Type u} {Role : Type v}
    (A₀ : ABox ConceptName Role ℕ) :
    Acc (fun B A => SingleStep A B) A₀ := by
  classical
  set V₀ := indivs A₀
  set Sub := aboxSubconcepts A₀
  set K := maxConceptSize Sub
  set E₀ := roleAssertions A₀
  set Bmax := assertionBound V₀.card Sub.card K E₀.card
  suffices h : ∀ n A, ReachInv V₀ Sub K E₀ A → Bmax - A.toFinset.card = n →
      Acc (fun B A => SingleStep A B) A from
    h (Bmax - A₀.toFinset.card) A₀ (reachInv_init A₀) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hInv hEq
    refine Acc.intro A fun B hStep => ?_
    obtain ⟨hInvB⟩ := reachInv_step hInv hStep
    have hLt : A.toFinset.card < B.toFinset.card := card_lt_of_singleStep hStep
    have hLe : B.toFinset.card ≤ Bmax := card_toFinset_le_of_reachInv hInvB
    have hDec : Bmax - B.toFinset.card < n := by omega
    exact ih (Bmax - B.toFinset.card) hDec B hInvB rfl

private theorem acc_step {ConceptName : Type u} {Role : Type v}
    (S : Branches ConceptName Role) :
    Acc (fun T S => Step S T) S := by
  classical
  let r : ABox ConceptName Role ℕ → ABox ConceptName Role ℕ → Prop :=
    fun B A => SingleStep A B
  have : Std.Irrefl r := ⟨fun A h => Nat.lt_irrefl _ (card_lt_of_singleStep h)⟩
  have hCut : ∀ {S T : Branches ConceptName Role},
      Step S T → Relation.CutExpand r T.val S.val := by
    intro S T hStep
    rcases hStep with ⟨A, hA, Bs, hExp, rfl⟩
    let D : Branches ConceptName Role := Bs.toFinset \ S.erase A
    refine ⟨D.val, A, ?_, ?_⟩
    · intro B hB
      have hB' : B ∈ Bs.toFinset := (Finset.mem_sdiff.mp hB).1
      exact ⟨Bs, hExp, List.mem_toFinset.mp hB'⟩
    · have hUnion : S.erase A ∪ Bs.toFinset = S.erase A ∪ D := by
        ext B
        simp only [D, Finset.mem_union, Finset.mem_sdiff]
        tauto
      have hDisj : Disjoint (S.erase A) D := Finset.disjoint_sdiff
      have hTval : (S.erase A ∪ Bs.toFinset).val = (S.erase A).val + D.val := by
        rw [hUnion, ← Finset.disjUnion_eq_union _ _ hDisj, Finset.disjUnion_val]
      have hSval : (S.erase A).val + {A} = S.val := by
        rw [add_comm, Multiset.singleton_add]
        exact Multiset.cons_erase hA
      change (S.erase A ∪ Bs.toFinset).val + {A} = S.val + D.val
      rw [hTval, add_right_comm, hSval]
  have hAccVal : Acc (Relation.CutExpand r) S.val :=
    Relation.acc_of_singleton fun A _ => (acc_singleStep A).cutExpand
  have hLift : ∀ (m : Multiset (ABox ConceptName Role ℕ)), Acc (Relation.CutExpand r) m →
      ∀ (U : Branches ConceptName Role), U.val = m → Acc (fun T S => Step S T) U := by
    intro m hm
    induction hm with
    | intro m _ ih =>
      intro U hU
      refine Acc.intro U fun T hStep => ?_
      exact ih T.val (hU ▸ hCut hStep) T rfl
  exact hLift S.val hAccVal S rfl

end ClassicalTermination

private theorem exists_terminal_of_acc {ConceptName : Type u} {Role : Type v}
    (S : Branches ConceptName Role) (hAcc : Acc (fun T S => Step S T) S) :
    ∃ T, Relation.ReflTransGen Step S T ∧ Terminal T := by
  induction hAcc with
  | intro S _ ih =>
    by_cases hTerm : Terminal S
    · exact ⟨S, Relation.ReflTransGen.refl, hTerm⟩
    · have hEx : ∃ A ∈ S, ¬ Complete A := by
        by_contra hAll
        apply hTerm
        intro A hA
        by_contra hNotComp
        exact hAll ⟨A, hA, hNotComp⟩
      obtain ⟨A, hA, hNotComp⟩ := hEx
      obtain ⟨Bs, hExp⟩ : ∃ Bs, Expansion ConceptName Role A Bs := by
        by_contra hNone
        exact hNotComp hNone
      classical
      let S' : Branches ConceptName Role := S.erase A ∪ Bs.toFinset
      have hStep : Step S S' := ⟨A, hA, Bs, hExp, rfl⟩
      obtain ⟨T, hReach, hTTerm⟩ := ih S' hStep
      exact ⟨T, Relation.ReflTransGen.head hStep hReach, hTTerm⟩

end Termination

/-! ### Part 4: Soundness and completeness -/

section SoundnessCompleteness

private theorem consistent_of_expansion_branch {ConceptName : Type u} {Role : Type v}
    {A : ABox ConceptName Role ℕ} {Bs : List (ABox ConceptName Role ℕ)}
    (hExp : Expansion ConceptName Role A Bs) {B : ABox ConceptName Role ℕ} (hB : B ∈ Bs)
    (hCon : Consistent.{u, v, 0, d} [] B) :
    Consistent.{u, v, 0, d} [] A := by
  obtain ⟨I, hT, hModel⟩ := hCon
  exact ⟨I, hT, fun α hα => hModel α (expansion_subset hExp hB α hα)⟩

private theorem exists_consistent_branch_of_expansion {ConceptName : Type u} {Role : Type v}
    {A : ABox ConceptName Role ℕ} {Bs : List (ABox ConceptName Role ℕ)}
    (hExp : Expansion ConceptName Role A Bs)
    (hCon : Consistent.{u, v, 0, d} [] A) :
    ∃ B ∈ Bs, Consistent.{u, v, 0, d} [] B := by
  obtain ⟨I, hT, hModel⟩ := hCon
  cases hExp with
  | @conj C D x hCD _ =>
    have hSat := hModel (.concept (C.and D) x) hCD
    obtain ⟨hSatC, hSatD⟩ := Satisfies.and_iff_and.mp hSat
    refine ⟨[.concept C x, .concept D x] ++ A, by simp, I, hT, fun α hα => ?_⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hα
    rcases hα with rfl | rfl | hα
    · exact hSatC
    · exact hSatD
    · exact hModel α hα
  | @disj C D x hCD _ _ =>
    have hSat := hModel (.concept (C.or D) x) hCD
    rcases Satisfies.or_iff_or.mp hSat with hSatC | hSatD
    · refine ⟨.concept C x :: A, by simp, I, hT, fun α hα => ?_⟩
      rcases List.mem_cons.mp hα with rfl | hα
      · exact hSatC
      · exact hModel α hα
    · refine ⟨.concept D x :: A, by simp, I, hT, fun α hα => ?_⟩
      rcases List.mem_cons.mp hα with rfl | hα
      · exact hSatD
      · exact hModel α hα
  | @existsRole C r x y hEx _ fresh =>
    have hSat := hModel (.concept (dynDiamond r C) x) hEx
    obtain ⟨w, hEdge, hSatC⟩ := Satisfies.dynDiamond_iff_exists.mp hSat
    have hyx : y ≠ x := fresh (.concept (dynDiamond r C) x) hEx
    let I' : Interpretation.{u, v, 0, d} ConceptName Role ℕ :=
      { Domain := I.Domain
        nonempty_domain := I.nonempty_domain
        modal := I.modal
        individual := fun z => if z = y then w else I.individual z }
    refine ⟨[.concept C y, .role r x y] ++ A, by simp, I', hT, fun α hα => ?_⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hα
    rcases hα with rfl | rfl | hα
    · simp only [Assertion.Holds, I', ↓reduceIte]
      exact hSatC
    · have hxy : x ≠ y := hyx.symm
      simpa [Assertion.Holds, I', hxy] using hEdge
    · have hfr := fresh α hα
      cases α with
      | concept E z =>
        have hzy : z ≠ y := hfr.symm
        simpa [Assertion.Holds, I', hzy] using hModel (.concept E z) hα
      | role s z₁ z₂ =>
        have hz₁y : z₁ ≠ y := hfr.1.symm
        have hz₂y : z₂ ≠ y := hfr.2.symm
        simpa [Assertion.Holds, I', hz₁y, hz₂y] using hModel (.role s z₁ z₂) hα
  | @forallRole C r x y hAll hEdge _ =>
    have hSat := hModel (.concept (dynBox r C) x) hAll
    have hRel := hModel (.role r x y) hEdge
    have hSatC := Satisfies.dynBox_iff_forall.mp hSat (I.individual y) hRel
    refine ⟨.concept C y :: A, by simp, I, hT, fun α hα => ?_⟩
    rcases List.mem_cons.mp hα with rfl | hα
    · exact hSatC
    · exact hModel α hα

private theorem collectionConsistent_iff_of_step {ConceptName : Type u} {Role : Type v}
    {S T : Branches ConceptName Role} (hStep : Step S T) :
    CollectionConsistent.{u, v, d} T ↔ CollectionConsistent.{u, v, d} S := by
  classical
  rcases hStep with ⟨A, hA, Bs, hExp, rfl⟩
  constructor
  · rintro ⟨B, hB, hCon⟩
    simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hB
    rcases hB with ⟨_, hBS⟩ | hBBs
    · exact ⟨B, hBS, hCon⟩
    · exact ⟨A, hA, consistent_of_expansion_branch hExp hBBs hCon⟩
  · rintro ⟨A', hA'S, hCon⟩
    by_cases hEq : A' = A
    · subst hEq
      obtain ⟨B, hBBs, hConB⟩ := exists_consistent_branch_of_expansion hExp hCon
      exact ⟨B, Finset.mem_union_right _ (List.mem_toFinset.mpr hBBs), hConB⟩
    · exact ⟨A', Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hEq, hA'S⟩), hCon⟩

private theorem collectionConsistent_iff_of_reflTransGen {ConceptName : Type u} {Role : Type v}
    {S T : Branches ConceptName Role} (h : Relation.ReflTransGen Step S T) :
    CollectionConsistent.{u, v, d} T ↔ CollectionConsistent.{u, v, d} S := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hStep ih => exact (collectionConsistent_iff_of_step hStep).trans ih

private def freshNat {ConceptName : Type u} {Role : Type v} :
    ABox ConceptName Role ℕ → ℕ
  | [] => 0
  | .concept _ x :: rest => max (x + 1) (freshNat rest)
  | .role _ x y :: rest => max (max (x + 1) (y + 1)) (freshNat rest)

private theorem fresh_freshNat {ConceptName : Type u} {Role : Type v}
    (A : ABox ConceptName Role ℕ) : Fresh (freshNat A) A := by
  suffices h : ∀ n, freshNat A ≤ n → Fresh n A from h (freshNat A) (le_refl _)
  induction A with
  | nil =>
    intro _ _ α hα
    cases hα
  | cons α rest ih =>
    intro n hn β hβ
    rcases List.mem_cons.mp hβ with hEq | hβ'
    · subst hEq
      cases β with
      | concept C x =>
        simp only [freshNat] at hn
        omega
      | role r x y =>
        simp only [freshNat] at hn
        exact ⟨by omega, by omega⟩
    · cases α with
      | concept C x =>
        simp only [freshNat] at hn
        exact ih n (le_trans (le_max_right _ _) hn) β hβ'
      | role r x y =>
        simp only [freshNat] at hn
        exact ih n (le_trans (le_max_right _ _) hn) β hβ'

private def canonicalInterpretation {ConceptName : Type u} {Role : Type v}
    (A : ABox ConceptName Role ℕ) : Interpretation.{u, v, 0, d} ConceptName Role ℕ where
  Domain := ULift.{d} ℕ
  nonempty_domain := ⟨ULift.up 0⟩
  modal :=
    { r := fun r x ys => Assertion.role r x.down (ys PUnit.unit).down ∈ A
      v := fun x p => Assertion.concept (.atom p) x.down ∈ A }
  individual := ULift.up

private theorem canonicalInterpretation_satisfies {ConceptName : Type u} {Role : Type v}
    {A : ABox ConceptName Role ℕ} (hComp : Complete A) (hOpen : Open A)
    {C : Concept ConceptName Role} (hC : IsNNF ConceptName Role C) :
    ∀ x : ℕ, Assertion.concept C x ∈ A →
      Satisfies (canonicalInterpretation.{u, v, d} A).modal (ULift.up x) C := by
  induction hC with
  | atom p =>
    intro x hmem
    exact hmem
  | negAtom p =>
    intro x hmem hAtom
    exact hOpen ⟨p, x, hAtom, hmem⟩
  | @conj C D _ _ ihC ihD =>
    intro x hmem
    have hBoth : Assertion.concept C x ∈ A ∧ Assertion.concept D x ∈ A := by
      by_contra hMissing
      exact hComp ⟨_, Expansion.conj hmem hMissing⟩
    exact Satisfies.and_iff_and.mpr ⟨ihC x hBoth.1, ihD x hBoth.2⟩
  | @disj C D _ _ ihC ihD =>
    intro x hmem
    by_cases h1 : Assertion.concept C x ∈ A
    · exact Satisfies.or_iff_or.mpr (Or.inl (ihC x h1))
    · by_cases h2 : Assertion.concept D x ∈ A
      · exact Satisfies.or_iff_or.mpr (Or.inr (ihD x h2))
      · exact (hComp ⟨_, Expansion.disj hmem h1 h2⟩).elim
  | @existsRole r C _ ihC =>
    intro x hmem
    have hWit : ∃ z : ℕ, Assertion.concept C z ∈ A ∧ Assertion.role r x z ∈ A := by
      by_contra hMissing
      exact hComp ⟨_, Expansion.existsRole hmem hMissing (fresh_freshNat A)⟩
    obtain ⟨z, hCz, hrxz⟩ := hWit
    exact Satisfies.dynDiamond_iff_exists.mpr ⟨ULift.up z, hrxz, ihC z hCz⟩
  | @forallRole r C _ ihC =>
    intro x hmem
    apply Satisfies.dynBox_iff_forall.mpr
    intro w hRel
    have hCz : Assertion.concept C w.down ∈ A := by
      by_contra hMissing
      exact hComp ⟨_, Expansion.forallRole hmem hRel hMissing⟩
    exact ihC w.down hCz

private theorem consistent_of_complete_open {ConceptName : Type u} {Role : Type v}
    {A : ABox ConceptName Role ℕ} (hNNF : NNFBox A) (hComp : Complete A) (hOpen : Open A) :
    Consistent.{u, v, 0, d} [] A := by
  refine ⟨canonicalInterpretation.{u, v, d} A, (fun _ hg => by cases hg), fun α hα => ?_⟩
  cases α with
  | concept C x =>
    exact canonicalInterpretation_satisfies hComp hOpen (hNNF C x hα) x hα
  | role r x y =>
    exact hα

private theorem open_of_consistent {ConceptName : Type u} {Role : Type v}
    {A : ABox ConceptName Role ℕ} (hCon : Consistent.{u, v, 0, d} [] A) :
    Open A := by
  obtain ⟨I, _, hModel⟩ := hCon
  rintro ⟨p, x, hPos, hNeg⟩
  exact hModel (.concept (.not (.atom p)) x) hNeg (hModel (.concept (.atom p) x) hPos)

private theorem accepts_iff_collectionConsistent {ConceptName : Type u} {Role : Type v}
    {T : Branches ConceptName Role} (hNNF : NNFBranches T) (hTerm : Terminal T) :
    Accepts T ↔ CollectionConsistent.{u, v, d} T := by
  constructor
  · rintro ⟨A, hA, hOpen⟩
    exact ⟨A, hA, consistent_of_complete_open (hNNF A hA) (hTerm A hA) hOpen⟩
  · rintro ⟨A, hA, hCon⟩
    exact ⟨A, hA, open_of_consistent hCon⟩

end SoundnessCompleteness

/-! ### Part 5: Initial concept query and main theorem -/

section MainTheorem

private theorem initialConcept_spec {ConceptName : Type u} {Role : Type v}
    (C₀ : Concept ConceptName Role) (x₀ : ℕ) (hC₀ : IsNNF ConceptName Role C₀) :
    NNFBranches (initialConcept C₀ x₀) ∧
    (CollectionConsistent.{u, v, d} (initialConcept C₀ x₀) ↔
      ConceptSatisfiable.{u, v, d} [] C₀) := by
  constructor
  · intro A hA C x hCx
    simp only [initialConcept, Finset.mem_singleton] at hA
    subst hA
    simp only [List.mem_singleton] at hCx
    cases hCx
    exact hC₀
  · constructor
    · rintro ⟨A, hA, I, _, hModel⟩
      simp only [initialConcept, Finset.mem_singleton] at hA
      subst hA
      refine ⟨⟨I.Domain, I.nonempty_domain, I.modal, Empty.elim⟩,
        (fun _ hg => by cases hg), I.individual x₀, ?_⟩
      exact hModel (.concept C₀ x₀) (by simp)
    · rintro ⟨I, _, w, hw⟩
      refine ⟨[.concept C₀ x₀], by simp [initialConcept],
        ⟨I.Domain, I.nonempty_domain, I.modal, fun _ => w⟩,
        (fun _ hg => by cases hg), fun α hα => ?_⟩
      simp only [List.mem_singleton] at hα
      subst hα
      exact hw

/-- **Correctness of the ALC tableau algorithm.** `normalize p true` turns every concept into an
equivalent one in NNF with work at most `8 * conceptSize` (`NormalizationCorrect`). For every
finite set `S` of ABoxes in NNF: no infinite sequence of steps starts at `S`, whatever the rule
order and fresh names; some sequence reaches a terminal set; and every set `T` reachable from `S`
is in NNF, is consistent exactly when `S` is, and, if terminal, has an open ABox exactly when `S`
is consistent. For a concept `C₀` in NNF, `initialConcept C₀ x₀` is in NNF and is consistent
exactly when `C₀` is satisfiable with respect to the empty TBox. The ABox-consistency test is the
case `S = {A}` for an ABox `A` in NNF; an unsatisfiable answer is `¬ Accepts`.

The TBox is empty: these four rules do not implement general-TBox reasoning. Natural-number
individual names supply infinitely many syntactically fresh witnesses; their denotations need
not be distinct. A supplied concept name expands truth and falsity as `P ∨ ¬P` and `P ∧ ¬P`.
Linear work uses the syntax-tree cost model of `normalize`, with unit-cost names.

Baader and Sattler (2001) state linear-time NNF conversion without an explicit cost model (§3,
p. 7), the transformation rules and branch-set semantics (Fig. 1 and Def. 3, p. 7), termination
for a singleton concept start (Lemma 1(1), p. 8) and a singleton NNF ABox (§3.2, p. 10), one-step
consistency preservation for arbitrary finite sets of ABoxes (Lemma 1(2), p. 8), clash
inconsistency (Lemma 1(3), p. 8) and canonical-model consistency of complete open ABoxes
(Lemma 1(4), p. 8). The `8 * conceptSize` syntax-tree work bound for `normalize` and the
generalization of termination and reachability of a terminal set to arbitrary finite sets of NNF
ABoxes are ATLAS-specific statements proved here.

Source: [F. Baader and U. Sattler, *An Overview of Tableau Algorithms for Description Logics*
(§3, Fig. 1 and Def. 3, p. 7; Lemma 1(1)–(4), p. 8; §3.2, p. 10)][baader2001tableau] for the
rules, single-ABox termination, one-step consistency preservation, clash soundness and
canonical-model completeness; arbitrary-start termination on finite sets of ABoxes and the
`8 * conceptSize` work bound are derived here. -/
theorem tableau_correct (ConceptName : Type u) (Role : Type v) (p : ConceptName) :
    NormalizationCorrect.{u, v, d} (Role := Role) p ∧
    (∀ (S : Branches ConceptName Role), NNFBranches S →
      Acc (fun T S => Step S T) S ∧
      (∃ T, Relation.ReflTransGen Step S T ∧ Terminal T) ∧
      (∀ T, Relation.ReflTransGen Step S T →
        NNFBranches T ∧
        (CollectionConsistent.{u, v, d} T ↔ CollectionConsistent.{u, v, d} S) ∧
        (Terminal T → (Accepts T ↔ CollectionConsistent.{u, v, d} S)))) ∧
    (∀ (C₀ : Concept ConceptName Role) (x₀ : ℕ), IsNNF ConceptName Role C₀ →
      NNFBranches (initialConcept C₀ x₀) ∧
      (CollectionConsistent.{u, v, d} (initialConcept C₀ x₀) ↔
        ConceptSatisfiable.{u, v, d} [] C₀)) := by
  refine ⟨normalizationCorrect.{u, v, d} p, fun S hS => ?_, fun C₀ x₀ hC₀ =>
    initialConcept_spec.{u, v, d} C₀ x₀ hC₀⟩
  have hAcc : Acc (fun T S => Step S T) S := acc_step S
  refine ⟨hAcc, exists_terminal_of_acc S hAcc, fun T hReach => ?_⟩
  have hNNFT : NNFBranches T := nnfBranches_of_reflTransGen hS hReach
  have hConIff : CollectionConsistent.{u, v, d} T ↔ CollectionConsistent.{u, v, d} S :=
    collectionConsistent_iff_of_reflTransGen hReach
  exact ⟨hNNFT, hConIff, fun hTerm =>
    (accepts_iff_collectionConsistent.{u, v, d} hNNFT hTerm).trans hConIff⟩

end MainTheorem

end Cslib.Logic.Modal.ALC.TableauWanted
