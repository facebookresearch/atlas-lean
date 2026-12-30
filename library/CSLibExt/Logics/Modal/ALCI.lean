/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ALCQIO

/-!
# ALCI concepts

ALCI extends ALC by inverse roles. Over concept names and role names, a role is a role name `s` or
its formal inverse `s⁻` (`Cslib.Logic.Modal.ALCQIO.Role`), and the ALCI concepts are built from the
concept names by falsehood, negation, disjunction and the existential restriction `∃r.C` along a
role `r`; truth, conjunction and the universal restriction `∀r.C` are abbreviations. An ALC
interpretation interprets a role name by its relation and the inverse `s⁻` by the converse of the
relation of `s`, and the concepts are interpreted in the resulting modal model. This file shows
that the inverse of every role denotes the converse of its relation, that the existential and
universal restrictions are interpreted along these relations, that the ALC concepts embed into the
ALCI concepts with the same interpretation, and that every ALCI concept is an ALCQIO concept
without nominals.
-/

public section

namespace Cslib.Logic.Modal.ALCI

open scoped Cslib.Logic
open ALCQIO (Role)

universe u v w d

/-- **ALCI concepts.** Fix sets of concept names $N_C$ and role names $N_R$. A role $r$ is a role
name $s \in N_R$ or its formal inverse $s^-$, with $(s^-)^- = s$. The ALCI concepts are generated
by

$$C ::= A \mid \bot \mid \neg C \mid C \sqcup D \mid \exists r.C,$$

with $A \in N_C$ and $r$ a role; truth, conjunction and the universal restriction abbreviate
$\top = \neg\bot$, $C \sqcap D = \neg(\neg C \sqcup \neg D)$ and
$\forall r.C = \neg\exists r.\neg C$. They extend the ALC concepts, whose existential and universal
restrictions are along role names, by allowing a role name or its formal inverse in these
restrictions.

Taking falsehood, negation, disjunction and the existential restriction as the primitives, with one
modality of the indexed unary modal language for each role as for the ALC concepts, is introduced
here.

Source: as defined on the repository page
[ALCI concepts](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Logic/modal-logic/description-logics/extended-description-logics/circumscription-and-roles/alci-concepts.md),
which credits [P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in
Description Logic* (§2, Figure 1 (p. 720) and the paragraph on the fragments of ALCQIO
(p. 721))][bonatti2009circumscription] (not read; unverified). -/
abbrev Concept (ConceptName : Type u) (RoleName : Type v) :=
  Proposition (PFunctor.linear.{v, 0} (Role RoleName)) ConceptName

variable {ConceptName : Type u} {RoleName : Type v} {Individual : Type w}

/-- **Interpretation of ALCI roles.** Let $\mathcal I$ be an ALC interpretation, with domain
$\Delta^{\mathcal I}$ and a binary relation $s^{\mathcal I}$ on $\Delta^{\mathcal I}$ for each role
name $s$. The role name $s$ denotes $s^{\mathcal I}$, and its formal inverse denotes the converse

$$(s^-)^{\mathcal I} = \{(d, e) \mid (e, d) \in s^{\mathcal I}\}.$$

An inverse is not a second, independently interpreted role name: its relation is determined by
$s^{\mathcal I}$.

Interpreting the roles in the ALC interpretations, with $s^{\mathcal I}$ the relation of the
modality of $s$ in the modal model of $\mathcal I$, is introduced here.

Source: as defined on the repository page
[ALCI concepts](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Logic/modal-logic/description-logics/extended-description-logics/circumscription-and-roles/alci-concepts.md),
which credits [P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in
Description Logic* (§2, Figure 1 (p. 720) and the paragraph on the fragments of ALCQIO
(p. 721))][bonatti2009circumscription] (not read; unverified). -/
def roleRelation (I : ALC.Interpretation.{u, v, w, d} ConceptName RoleName Individual) :
    Role RoleName → I.Domain → I.Domain → Prop
  | .name s => I.modal.toFrame.diagonal s
  | .inv s => fun x y => I.modal.toFrame.diagonal s y x

/-- **Interpretation of ALCI concepts.** Let $\mathcal I$ be an ALC interpretation, with domain
$\Delta^{\mathcal I}$, and let each role $r$ denote $r^{\mathcal I}$: $s^{\mathcal I}$ for a role
name $s$ and $(s^-)^{\mathcal I} = \{(d, e) \mid (e, d) \in s^{\mathcal I}\}$ for its formal
inverse. The ALCI concepts are interpreted in the modal model on $\Delta^{\mathcal I}$ whose
modality for $r$ has the relation $r^{\mathcal I}$ and whose concept names hold as in
$\mathcal I$. An element $d$ lies in the extension $C^{\mathcal I}$ of a concept $C$ when it
satisfies $C$ in this model, so the Boolean operations are interpreted as in ALC and

$$(\exists r.C)^{\mathcal I} = \{d \mid \exists e,\ (d, e) \in r^{\mathcal I},\
  e \in C^{\mathcal I}\}.$$

Interpreting the ALCI concepts in this modal model is introduced here.

Source: as defined on the repository page
[ALCI concepts](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Logic/modal-logic/description-logics/extended-description-logics/circumscription-and-roles/alci-concepts.md),
which credits [P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in
Description Logic* (§2, Figure 1 (p. 720) and the paragraph on the fragments of ALCQIO
(p. 721))][bonatti2009circumscription] (not read; unverified). -/
def model (I : ALC.Interpretation.{u, v, w, d} ConceptName RoleName Individual) :
    Model I.Domain (PFunctor.linear.{v, 0} (Role RoleName)) ConceptName where
  toFrame := Frame.ofRelations (roleRelation I)
  v := I.modal.v

/-- **Relation of a role name.** Let $\mathcal I$ be an ALC interpretation and $s$ a role name. As
an ALCI role, $s$ denotes the relation $s^{\mathcal I}$ of $\mathcal I$: $(d, e) \in s^{\mathcal I}$
exactly when the modality of $s$ in the modal model of $\mathcal I$ relates $d$ to $e$.

Source: derived here. -/
theorem roleRelation_name (I : ALC.Interpretation.{u, v, w, d} ConceptName RoleName Individual)
    (s : RoleName) (x y : I.Domain) :
    roleRelation I (.name s) x y ↔ I.modal.toFrame.diagonal s x y := by
  rw [roleRelation]

/-- **Relation of an inverse role.** Let $\mathcal I$ be an ALC interpretation and $s$ a role
name. The formal inverse $s^-$ denotes the converse of $s^{\mathcal I}$:
$(d, e) \in (s^-)^{\mathcal I}$ exactly when $(e, d) \in s^{\mathcal I}$.

Source: derived here. -/
theorem roleRelation_inv (I : ALC.Interpretation.{u, v, w, d} ConceptName RoleName Individual)
    (s : RoleName) (x y : I.Domain) :
    roleRelation I (.inv s) x y ↔ I.modal.toFrame.diagonal s y x := by
  rw [roleRelation]

/-- **The inverse of a role denotes the converse relation.** Let $\mathcal I$ be an ALC
interpretation and $r$ a role, a role name or the formal inverse of one, and let $r^-$ be the
inverse of $r$, with $(s^-)^- = s$ for a role name $s$. Then $(d, e) \in (r^-)^{\mathcal I}$ exactly
when $(e, d) \in r^{\mathcal I}$. In particular, $(s^-)^-$ denotes $s^{\mathcal I}$ again.

Source: derived here. -/
theorem roleRelation_inverse (I : ALC.Interpretation.{u, v, w, d} ConceptName RoleName Individual)
    (r : Role RoleName) (x y : I.Domain) :
    roleRelation I r.inverse x y ↔ roleRelation I r y x := by
  cases r <;> simp [roleRelation, ALCQIO.Role.inverse]

/-- **Relations of the modal model.** Let $\mathcal I$ be an ALC interpretation and $r$ a role. In
the modal model in which the ALCI concepts are interpreted, the modality of $r$ relates $d$ to $e$
exactly when $(d, e) \in r^{\mathcal I}$.

Source: derived here. -/
theorem model_diagonal (I : ALC.Interpretation.{u, v, w, d} ConceptName RoleName Individual)
    (r : Role RoleName) (x y : I.Domain) :
    (model I).toFrame.diagonal r x y ↔ roleRelation I r x y := by
  simp [model, Frame.diagonal, Frame.ofRelations]

/-- **Concept names in the modal model.** Let $\mathcal I$ be an ALC interpretation. In the modal
model in which the ALCI concepts are interpreted, every concept name holds at the same elements as
in the modal model of $\mathcal I$.

Source: derived here. -/
theorem model_v (I : ALC.Interpretation.{u, v, w, d} ConceptName RoleName Individual) :
    (model I).v = I.modal.v := by
  rw [model]

/-- **A role name and its inverse have converse relations.** Let $\mathcal I$ be an ALC
interpretation and $s$ a role name. In the modal model in which the ALCI concepts are interpreted,
the modality of $s$ relates $d$ to $e$ exactly when the modality of $s^-$ relates $e$ to $d$.

Source: derived here. -/
instance diagonalInverse_model (I : ALC.Interpretation.{u, v, w, d} ConceptName RoleName Individual)
    (s : RoleName) : (model I).toFrame.DiagonalInverse (Role.name s) (Role.inv s) :=
  ⟨fun x y => by rw [model_diagonal, model_diagonal, roleRelation_name, roleRelation_inv]⟩

/-- **Interpretation of the existential restriction.** Let $\mathcal I$ be an ALC interpretation,
$r$ a role and $C$ an ALCI concept. An element $d$ lies in $(\exists r.C)^{\mathcal I}$ exactly when
some $e$ with $(d, e) \in r^{\mathcal I}$ lies in $C^{\mathcal I}$.

Source: derived here. -/
theorem satisfies_diamond_iff
    (I : ALC.Interpretation.{u, v, w, d} ConceptName RoleName Individual) (r : Role RoleName)
    (C : Concept ConceptName RoleName) (x : I.Domain) :
    Satisfies (model I) x (d⟨r⟩C) ↔ ∃ y, roleRelation I r x y ∧ Satisfies (model I) y C := by
  rw [derivation_def, Satisfies.dynDiamond_iff_exists]
  simp only [model_diagonal, ← derivation_def]

/-- **Interpretation of the universal restriction.** Let $\mathcal I$ be an ALC interpretation, $r$
a role and $C$ an ALCI concept. An element $d$ lies in $(\forall r.C)^{\mathcal I}$ exactly when
every $e$ with $(d, e) \in r^{\mathcal I}$ lies in $C^{\mathcal I}$.

Source: derived here. -/
theorem satisfies_box_iff
    (I : ALC.Interpretation.{u, v, w, d} ConceptName RoleName Individual) (r : Role RoleName)
    (C : Concept ConceptName RoleName) (x : I.Domain) :
    Satisfies (model I) x (d[r]C) ↔ ∀ y, roleRelation I r x y → Satisfies (model I) y C := by
  rw [derivation_def, Satisfies.dynBox_iff_forall]
  simp only [model_diagonal, ← derivation_def]

/-- **ALC concepts as ALCI concepts.** Every ALC concept is read as an ALCI concept: concept
names, falsehood, negation and disjunction are kept, and the existential restriction $\exists s.C$
along a role name $s$ becomes the existential restriction along the role $s$.

Reading the ALC concepts as ALCI concepts in this way is introduced here.

Source: as defined on the repository page
[ALCI concepts](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Logic/modal-logic/description-logics/extended-description-logics/circumscription-and-roles/alci-concepts.md),
which credits [P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in
Description Logic* (§2, Figure 1 (p. 720) and the paragraph on the fragments of ALCQIO
(p. 721))][bonatti2009circumscription] (not read; unverified). -/
def ofALC : ALC.Concept ConceptName RoleName → Concept ConceptName RoleName
  | .atom A => .atom A
  | .false => .false
  | .not C => .not (ofALC C)
  | .or C D => .or (ofALC C) (ofALC D)
  | .triangle s Cs => .triangle (Role.name s) fun i => ofALC (Cs i)

/-- **ALC concepts keep their interpretation as ALCI concepts.** Let $\mathcal I$ be an ALC
interpretation and $C$ an ALC concept. An element lies in the extension of $C$ read as an ALCI
concept exactly when it lies in $C^{\mathcal I}$, the extension of $C$ as an ALC concept.

Source: derived here. -/
theorem satisfies_ofALC (I : ALC.Interpretation.{u, v, w, d} ConceptName RoleName Individual)
    (C : ALC.Concept ConceptName RoleName) (x : I.Domain) :
    Satisfies (model I) x (ofALC C) ↔ Satisfies I.modal x C := by
  induction C generalizing x with
  | atom A => simp [ofALC, Satisfies, model_v]
  | false => simp [ofALC, Satisfies]
  | not C ih => simp [ofALC, Satisfies, ih]
  | or C D ihC ihD => simp [ofALC, Satisfies, ihC, ihD]
  | triangle s Cs ih =>
    have hr : ∀ ws : PUnit → I.Domain, (model I).r (Role.name s) x ws ↔ I.modal.r s x ws := by
      intro ws
      simp only [model, Frame.ofRelations, roleRelation_name, Frame.diagonal]
    simp only [ofALC, Satisfies]
    constructor
    · rintro ⟨ws, hws, hC⟩
      exact ⟨ws, (hr ws).1 hws, fun i => (ih i (ws i)).1 (hC i)⟩
    · rintro ⟨ws, hws, hC⟩
      exact ⟨ws, (hr ws).2 hws, fun i => (ih i (ws i)).2 (hC i)⟩

/-- **ALCI concepts as ALCQIO concepts.** Every ALCI concept is read as an ALCQIO concept, over any
set of individual names: concept names, falsehood, negation and disjunction are kept, and the
existential restriction $\exists r.C$ along a role $r$ becomes the ALCQIO existential restriction
along $r$.

Reading the ALCI concepts as ALCQIO concepts in this way is introduced here.

Source: as defined on the repository page
[ALCI concepts](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Logic/modal-logic/description-logics/extended-description-logics/circumscription-and-roles/alci-concepts.md),
which credits [P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in
Description Logic* (§2, Figure 1 (p. 720) and the paragraph on the fragments of ALCQIO
(p. 721))][bonatti2009circumscription] (not read; unverified). -/
def toALCQIO : Concept ConceptName RoleName → ALCQIO.Concept ConceptName RoleName Individual
  | .atom A => ALCQIO.Concept.name A
  | .false => .false
  | .not C => .not (toALCQIO C)
  | .or C D => .or (toALCQIO C) (toALCQIO D)
  | .triangle r Cs => .triangle (ALCQIO.Operator.existential r) fun i => toALCQIO (Cs i)

/-- **ALCI concepts are ALCQIO concepts without nominals.** For every ALCI concept $C$, no nominal
occurs in the ALCQIO concept that $C$ is read as, so it is an ALCQI concept.

Source: derived here. -/
theorem isALCQI_toALCQIO (C : Concept ConceptName RoleName) :
    (toALCQIO (Individual := Individual) C).IsALCQI := by
  induction C with
  | atom A => simp [toALCQIO, ALCQIO.Concept.name, ALCQIO.Concept.IsALCQI]
  | false => simp [toALCQIO, ALCQIO.Concept.IsALCQI]
  | not C ih => simpa [toALCQIO, ALCQIO.Concept.IsALCQI] using ih
  | or C D ihC ihD => simpa [toALCQIO, ALCQIO.Concept.IsALCQI] using ⟨ihC, ihD⟩
  | triangle r Cs ih => simpa [toALCQIO, ALCQIO.Concept.IsALCQI] using ih

end Cslib.Logic.Modal.ALCI
