/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ALC
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Order.Defs.PartialOrder

/-!
# Circumscribed ALC knowledge bases

Circumscription gives a knowledge base a nonmonotonic semantics: a pattern splits the concept and
role names into minimized, fixed and varying ones and orders the minimized names by priority, and
the models kept are the models of the TBox and ABox that no other such model improves on.

## Main definitions

* `Pattern`: a circumscription pattern.
* `KnowledgeBase`: a pattern with a TBox and an ABox whose names it partitions.
* `Semantics`: the preference relation, the models, concept satisfiability, instance checking and
  three restrictions on the pattern, each with its defining law.
* `circumscribedKnowledgeBase`: the semantics of a circumscribed knowledge base.

## Implementation notes

Each field of `circumscribedKnowledgeBase` is the right-hand side of its law, so every law holds by
definition. The models are defined through the preference relation, so both are bound first.

## References

* [P. A. Bonatti, C. Lutz and F. Wolter, *The complexity of circumscription in DLs*
  (§2.2, Definitions 1–3, pp. 725–726; §5, Definition 19, p. 745; §6, Definition 23,
  p. 747)][bonatti2009circumscription]
-/

@[expose] public section

namespace Cslib.Logic.Modal.ALC.Circumscription

universe u v w d

/-- Tagged concept and role names. -/
abbrev PredicateName (ConceptName : Type u) (Role : Type v) := ConceptName ⊕ Role

/-- All predicate names occurring in a concept, including its role restrictions. -/
def conceptPredicates {ConceptName : Type u} {Role : Type v}
    (C : Concept ConceptName Role) : Set (PredicateName ConceptName Role) :=
  match C with
  | .atom p => {Sum.inl p}
  | .false => ∅
  | .not C => conceptPredicates C
  | .or C D => conceptPredicates C ∪ conceptPredicates D
  | .triangle r Cs => {p | p = Sum.inr r ∨ ∃ i, p ∈ conceptPredicates (Cs i)}

/-- Predicate names occurring in an ABox assertion. -/
def assertionPredicates {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    (α : Assertion ConceptName Role Individual) : Set (PredicateName ConceptName Role) :=
  match α with
  | .concept C _ => conceptPredicates C
  | .role r _ _ => {Sum.inr r}

/-- Predicate names occurring on either side of an inclusion or in an assertion. -/
def boxPredicates {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    (T : TBox ConceptName Role) (A : ABox ConceptName Role Individual) :
    Set (PredicateName ConceptName Role) :=
  {p | (∃ g ∈ T, p ∈ conceptPredicates g.lhs ∪ conceptPredicates g.rhs) ∨
    ∃ α ∈ A, p ∈ assertionPredicates α}

/-- A circumscription pattern: three pairwise disjoint sets of predicate names (concept names and
role names), the minimized, the fixed and the varying names, together with a partial order on the
minimized names whose strict part is the priority order. -/
structure Pattern (ConceptName : Type u) (Role : Type v) where
  minimized : Set (PredicateName ConceptName Role)
  fixed : Set (PredicateName ConceptName Role)
  varying : Set (PredicateName ConceptName Role)
  minimized_fixed : Disjoint minimized fixed
  minimized_varying : Disjoint minimized varying
  fixed_varying : Disjoint fixed varying
  priority : PartialOrder {p : PredicateName ConceptName Role // p ∈ minimized}

/-- A higher-priority minimized predicate precedes a lower-priority one. -/
def higherPriority {ConceptName : Type u} {Role : Type v}
    (CP : Pattern ConceptName Role) (q p : PredicateName ConceptName Role) : Prop :=
  ∃ (hq : q ∈ CP.minimized) (hp : p ∈ CP.minimized),
    CP.priority.lt ⟨q, hq⟩ ⟨p, hp⟩

/-- The unary or binary argument type of a tagged predicate. -/
def Arguments {ConceptName : Type u} {Role : Type v} (D : Type d)
    (p : PredicateName ConceptName Role) : Type d :=
  match p with
  | .inl _ => D
  | .inr _ => D × D

/-- The extension of a concept name or a role name in an ALC interpretation. -/
def extension {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    (I : Interpretation.{u, v, w, d} ConceptName Role Individual)
    (p : PredicateName ConceptName Role) : Set (Arguments I.Domain p) :=
  match p with
  | .inl c => {x | I.modal.v x c}
  | .inr r => {xy | I.modal.toFrame.diagonal r xy.1 xy.2}

/-- Pull an extension back along a literal equality of interpretation domains. -/
def transportedExtension {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    (I J : Interpretation.{u, v, w, d} ConceptName Role Individual)
    (h : I.Domain = J.Domain) (p : PredicateName ConceptName Role) :
    Set (Arguments I.Domain p) :=
  {x | cast (congrArg (fun D => Arguments D p) h) x ∈ extension J p}

/-- A pattern together with boxes whose used predicates it partitions exactly. -/
structure KnowledgeBase (ConceptName : Type u) (Role : Type v) (Individual : Type w) where
  pattern : Pattern ConceptName Role
  tbox : TBox ConceptName Role
  abox : ABox ConceptName Role Individual
  partition : pattern.minimized ∪ pattern.fixed ∪ pattern.varying = boxPredicates tbox abox

/-- The semantics of a circumscribed knowledge base with minimized names M, fixed names F, varying
names V, strict priority order ≺, TBox T and ABox A: a preference relation, under which an
interpretation I is preferred to J exactly when I and J have the same domain and the same individual
denotations, every fixed name has the same extension in both, every minimized name p whose extension
in I is not contained in its extension in J has a minimized name q ≺ p whose extension in I is
strictly contained in its extension in J, and some minimized name p has its extension in I strictly
contained in its extension in J while every minimized name q ≺ p has the same extension in both; its
models, the models of T and A to which no model of T and A is preferred; concept satisfiability,
under which a concept is satisfiable when some model has an element in its extension; instance
reasoning, under which an individual a is an instance of a concept C when the denotation of a lies
in the extension of C in every model; and three properties of the pattern: role-fixing when no role
name is minimized, role-minimizing when no role name is fixed, and concept-circumscribed when no
role name is minimized or fixed. -/
structure Semantics {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    (K : KnowledgeBase ConceptName Role Individual) where
  preferred : Interpretation.{u, v, w, d} ConceptName Role Individual →
    Interpretation.{u, v, w, d} ConceptName Role Individual → Prop
  preferred_iff (I J : Interpretation.{u, v, w, d} ConceptName Role Individual) :
    preferred I J ↔ ∃ h : I.Domain = J.Domain,
      (∀ a, cast h (I.individual a) = J.individual a) ∧
      (∀ p ∈ K.pattern.fixed, extension I p = transportedExtension I J h p) ∧
      (∀ p ∈ K.pattern.minimized,
        ¬ extension I p ⊆ transportedExtension I J h p →
        ∃ q ∈ K.pattern.minimized, higherPriority K.pattern q p ∧
          extension I q < transportedExtension I J h q) ∧
      (∃ p ∈ K.pattern.minimized, extension I p < transportedExtension I J h p ∧
        ∀ q ∈ K.pattern.minimized, higherPriority K.pattern q p →
          extension I q = transportedExtension I J h q)
  model : Interpretation.{u, v, w, d} ConceptName Role Individual → Prop
  model_iff (I : Interpretation.{u, v, w, d} ConceptName Role Individual) :
    model I ↔ I.ModelsTBox K.tbox ∧ I.ModelsABox K.abox ∧
      ¬ ∃ J : Interpretation.{u, v, w, d} ConceptName Role Individual,
        J.ModelsTBox K.tbox ∧ J.ModelsABox K.abox ∧ preferred J I
  satisfiable : Concept ConceptName Role → Prop
  satisfiable_iff (C : Concept ConceptName Role) :
    satisfiable C ↔ ∃ I : Interpretation.{u, v, w, d} ConceptName Role Individual,
      model I ∧ ∃ x, Satisfies I.modal x C
  instanceOf : Individual → Concept ConceptName Role → Prop
  instanceOf_iff (a : Individual) (C : Concept ConceptName Role) :
    instanceOf a C ↔ ∀ I : Interpretation.{u, v, w, d} ConceptName Role Individual,
      model I → Satisfies I.modal (I.individual a) C
  roleFixing : Prop
  roleFixing_iff : roleFixing ↔ ∀ r : Role, Sum.inr r ∉ K.pattern.minimized
  roleMinimizing : Prop
  roleMinimizing_iff : roleMinimizing ↔ ∀ r : Role, Sum.inr r ∉ K.pattern.fixed
  conceptCircumscribed : Prop
  conceptCircumscribed_iff : conceptCircumscribed ↔
    ∀ r : Role, Sum.inr r ∉ K.pattern.minimized ∪ K.pattern.fixed

-- These fields move unchanged from `main`; the structure docstrings describe them.
attribute [nolint docBlame] Pattern.minimized Pattern.fixed Pattern.varying Pattern.priority
  KnowledgeBase.pattern KnowledgeBase.tbox KnowledgeBase.abox
  Semantics.preferred Semantics.model Semantics.satisfiable Semantics.instanceOf
  Semantics.roleFixing Semantics.roleMinimizing Semantics.conceptCircumscribed

/-- **Circumscribed description logic knowledge bases.** Construct the preference, preferred-model
semantics, concept satisfiability, instance reasoning, and the role-fixing, role-minimizing and
concept-circumscribed refinements for every ALC knowledge base with a circumscription pattern.
`Pattern` supplies mutually disjoint minimized, fixed and varying predicates and a strict partial
priority order; `KnowledgeBase.partition` requires exactly the predicates occurring in both boxes.
The four preference conditions use identical domains and individual denotations, fixed extensions,
growth compensated by higher-priority decreases, and a strict decrease with unchanged
higher-priority predicates.
The strict relation of `PartialOrder` represents an arbitrary strict partial priority order via its
reflexive closure. No finiteness or well-foundedness of that order is required.

Bonatti, Lutz and Wolter, *The complexity of circumscription in DLs*, JAIR 35 (2009), 717–773,
[DOI 10.1613/jair.2763](https://doi.org/10.1613/jair.2763),
[arXiv:1401.3476v1](https://arxiv.org/abs/1401.3476v1), Definitions 1–3, 19 and 23. -/
def circumscribedKnowledgeBase {ConceptName : Type u} {Role : Type v}
    {Individual : Type w} (K : KnowledgeBase ConceptName Role Individual) :
    Semantics.{u, v, w, d} K :=
  let preferred (I J : Interpretation.{u, v, w, d} ConceptName Role Individual) : Prop :=
    ∃ h : I.Domain = J.Domain,
      (∀ a, cast h (I.individual a) = J.individual a) ∧
      (∀ p ∈ K.pattern.fixed, extension I p = transportedExtension I J h p) ∧
      (∀ p ∈ K.pattern.minimized,
        ¬ extension I p ⊆ transportedExtension I J h p →
        ∃ q ∈ K.pattern.minimized, higherPriority K.pattern q p ∧
          extension I q < transportedExtension I J h q) ∧
      (∃ p ∈ K.pattern.minimized, extension I p < transportedExtension I J h p ∧
        ∀ q ∈ K.pattern.minimized, higherPriority K.pattern q p →
          extension I q = transportedExtension I J h q)
  let model (I : Interpretation.{u, v, w, d} ConceptName Role Individual) : Prop :=
    I.ModelsTBox K.tbox ∧ I.ModelsABox K.abox ∧
      ¬ ∃ J : Interpretation.{u, v, w, d} ConceptName Role Individual,
        J.ModelsTBox K.tbox ∧ J.ModelsABox K.abox ∧ preferred J I
  { preferred := preferred
    preferred_iff := fun _ _ => Iff.rfl
    model := model
    model_iff := fun _ => Iff.rfl
    satisfiable := fun C => ∃ I : Interpretation.{u, v, w, d} ConceptName Role Individual,
      model I ∧ ∃ x, Satisfies I.modal x C
    satisfiable_iff := fun _ => Iff.rfl
    instanceOf := fun a C => ∀ I : Interpretation.{u, v, w, d} ConceptName Role Individual,
      model I → Satisfies I.modal (I.individual a) C
    instanceOf_iff := fun _ _ => Iff.rfl
    roleFixing := ∀ r : Role, Sum.inr r ∉ K.pattern.minimized
    roleFixing_iff := Iff.rfl
    roleMinimizing := ∀ r : Role, Sum.inr r ∉ K.pattern.fixed
    roleMinimizing_iff := Iff.rfl
    conceptCircumscribed := ∀ r : Role, Sum.inr r ∉ K.pattern.minimized ∪ K.pattern.fixed
    conceptCircumscribed_iff := Iff.rfl }

end Cslib.Logic.Modal.ALC.Circumscription
