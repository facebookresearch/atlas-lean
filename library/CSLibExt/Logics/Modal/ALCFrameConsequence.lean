/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ALC

/-!
# Frame consequence for ALC concepts
-/

public section

namespace Cslib.Logic.Modal.ALC

universe u v d

/-- **Frame for a set of role names.** For a set $R$ of role names, an $R$-frame $\mathcal F$ has a
nonempty domain $\Delta^{\mathcal F}$ and a binary relation $r^{\mathcal F}$ on
$\Delta^{\mathcal F}$ for each $r \in R$. It does not require $R$ to be finite.

The encoding of the role relations as a frame for the role names in $R$, as in an ALC
interpretation, is introduced here.

Source: as defined on the repository page
[Frame consequence for ALC concepts](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Logic/modal-logic/description-logics/extended-description-logics/circumscription-and-roles/alc-frame-consequence.md),
which credits [P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in
Description Logic* (§5, p. 746 (frame, frame validity, semantic consequence and restriction to
$R$), and Appendix C, p. 767 (pointed validity))][bonatti2009circumscription] (not read;
unverified). -/
structure RoleFrame (R : Type v) where
  /-- The domain $\Delta^{\mathcal F}$. -/
  Domain : Type d
  /-- The domain is nonempty. -/
  nonempty_domain : Nonempty Domain
  /-- The relation $r^{\mathcal F}$ for each role name $r \in R$. -/
  frame : Frame Domain (PFunctor.linear.{v, 0} R)

variable {ConceptName : Type u} {R : Type v}

/-- **Frame validity of an ALC concept.** For a set $R$ of role names, let $\mathrm{ALC}^R$ consist
of the ALC concepts whose role names lie in $R$, and let $\mathcal F$ be a frame with domain
$\Delta^{\mathcal F}$ and a binary relation $r^{\mathcal F}$ for each $r \in R$; an ALC
interpretation is based on $\mathcal F$ if it has exactly that domain and those role relations. For
a concept $C \in \mathrm{ALC}^R$, $\mathcal F \models C$ if $C^{\mathcal I} = \Delta^{\mathcal F}$
in every interpretation $\mathcal I$ based on $\mathcal F$. It does not require $R$ to be finite or
the domain to be nonempty.

The reading of $\mathrm{ALC}^R$ as the ALC concepts over the type $R$ of role names, and of the
interpretations based on $\mathcal F$ as the models of $\mathcal F$, which interpret the concept
names on its domain (individual names play no part in the extension of a concept), are introduced
here.

Source: as defined on the repository page
[Frame consequence for ALC concepts](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Logic/modal-logic/description-logics/extended-description-logics/circumscription-and-roles/alc-frame-consequence.md),
which credits [P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in
Description Logic* (§5, p. 746 (frame, frame validity, semantic consequence and restriction to
$R$), and Appendix C, p. 767 (pointed validity))][bonatti2009circumscription] (not read;
unverified). -/
def FrameValid {W : Type d} (F : Frame W (PFunctor.linear.{v, 0} R))
    (C : Concept ConceptName R) : Prop :=
  C.valid (modelsOfFrame (Atom := ConceptName) F)

/-- **Pointed frame validity of an ALC concept.** For a set $R$ of role names, let
$\mathrm{ALC}^R$ consist of the ALC concepts whose role names lie in $R$, and let $\mathcal F$ be a
frame with domain $\Delta^{\mathcal F}$ and a binary relation $r^{\mathcal F}$ for each $r \in R$;
an ALC interpretation is based on $\mathcal F$ if it has exactly that domain and those role
relations. In a pointed frame $(\mathcal F, d)$, where $d \in \Delta^{\mathcal F}$,
$(\mathcal F, d) \models C$ if $d \in C^{\mathcal I}$ in every interpretation $\mathcal I$ based on
$\mathcal F$. It does not require $R$ to be finite.

The reading of $\mathrm{ALC}^R$ as the ALC concepts over the type $R$ of role names, and of the
interpretations based on $\mathcal F$ as the models of $\mathcal F$, which interpret the concept
names on its domain, are introduced here.

Source: as defined on the repository page
[Frame consequence for ALC concepts](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Logic/modal-logic/description-logics/extended-description-logics/circumscription-and-roles/alc-frame-consequence.md),
which credits [P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in
Description Logic* (§5, p. 746 (frame, frame validity, semantic consequence and restriction to
$R$), and Appendix C, p. 767 (pointed validity))][bonatti2009circumscription] (not read;
unverified). -/
def PointedFrameValid {W : Type d} (F : Frame W (PFunctor.linear.{v, 0} R)) (x : W)
    (C : Concept ConceptName R) : Prop :=
  ∀ m ∈ modelsOfFrame (Atom := ConceptName) F, Satisfies m x C

/-- **Frame consequence.** For a set $R$ of role names, let $\mathrm{ALC}^R$ consist of the ALC
concepts whose role names lie in $R$. An $R$-frame $\mathcal F$ has a nonempty domain
$\Delta^{\mathcal F}$ and a binary relation $r^{\mathcal F}$ for each $r \in R$, and
$\mathcal F \models C$ if $C^{\mathcal I} = \Delta^{\mathcal F}$ in every interpretation
$\mathcal I$ based on $\mathcal F$. For $C, D \in \mathrm{ALC}^R$, $C \models_{\mathrm{fr}} D$ if
for every $R$-frame $\mathcal F$, $\mathcal F \models C$ implies $\mathcal F \models D$. This
compares frame validities, each of which independently quantifies over interpretations of concept
names; it is not the implication $C^{\mathcal I} \subseteq D^{\mathcal I}$ in each interpretation.
It does not require $R$ to be finite.

The reading of $\mathrm{ALC}^R$ as the ALC concepts over the type $R$ of role names, with the
$R$-frames ranging over those whose domains lie in one universe, is introduced here.

Source: as defined on the repository page
[Frame consequence for ALC concepts](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Logic/modal-logic/description-logics/extended-description-logics/circumscription-and-roles/alc-frame-consequence.md),
which credits [P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in
Description Logic* (§5, p. 746 (frame, frame validity, semantic consequence and restriction to
$R$), and Appendix C, p. 767 (pointed validity))][bonatti2009circumscription] (not read;
unverified). -/
def FrameConsequence (C D : Concept ConceptName R) : Prop :=
  ∀ F : RoleFrame.{v, d} R, FrameValid F.frame C → FrameValid F.frame D

theorem frameValid_iff {W : Type d} (F : Frame W (PFunctor.linear.{v, 0} R))
    (C : Concept ConceptName R) :
    FrameValid F C ↔
      ∀ m : Model W (PFunctor.linear.{v, 0} R) ConceptName, m.toFrame = F →
        ∀ w, Satisfies m w C := by
  rw [FrameValid]
  rfl

theorem pointedFrameValid_iff {W : Type d} (F : Frame W (PFunctor.linear.{v, 0} R)) (x : W)
    (C : Concept ConceptName R) :
    PointedFrameValid F x C ↔
      ∀ m : Model W (PFunctor.linear.{v, 0} R) ConceptName, m.toFrame = F → Satisfies m x C := by
  rw [PointedFrameValid]
  rfl

theorem frameConsequence_iff (C D : Concept ConceptName R) :
    FrameConsequence.{u, v, d} C D ↔
      ∀ F : RoleFrame.{v, d} R, FrameValid F.frame C → FrameValid F.frame D := by
  rw [FrameConsequence]

end Cslib.Logic.Modal.ALC
