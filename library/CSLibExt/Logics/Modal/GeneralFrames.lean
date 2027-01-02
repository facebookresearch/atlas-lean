/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.TransitiveTense

/-!
# General frames for tense logic

A general frame is a set of worlds with a relation and a family of admissible sets of worlds that
contains the empty set and is closed under the Boolean operations and under images along the
relation and its converse. A valuation sends each propositional variable to an admissible set and
extends to all tense formulas; validity in a general frame quantifies over these valuations only.
A Kripke frame is the general frame in which every set of worlds is admissible.

## Main definitions

* `Cslib.Modal.Tense.relImage`, `Cslib.Modal.Tense.relPreimage`: the maps $R[\cdot]$ and
  $R^{-1}[\cdot]$.
* `Cslib.Modal.Tense.GeneralFrame`: general frames.
* `Cslib.Modal.Tense.GeneralFrame.Valuation`: valuations in a general frame.
* `Cslib.Modal.Tense.GeneralFrame.extension`: the extension $V(\varphi)$ of a valuation.
* `Cslib.Modal.Tense.GeneralFrame.Satisfies`: satisfaction of a formula at a point.
* `Cslib.Modal.Tense.GeneralFrame.Valid`, `Cslib.Modal.Tense.GeneralFrame.ValidSet`: validity of
  a formula and of a set of formulas.
* `Cslib.Modal.Tense.KripkeFrame.toGeneralFrame`: a Kripke frame as a general frame.
-/

public section

namespace Cslib.Modal.Tense

universe u

variable {W : Type u}

/-- **Image along a relation.** For a binary relation $R$ on a set $X$ and $Y \subseteq X$,
$R[Y] = \{x \in X : Ryx \text{ for some } y \in Y\}$.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/`
`undecidable-modal-logics/decidability-of-properties-of-tense-logics/`
`general-frames-for-tense-logic.md`, which credits [Q. Chen and T. Takahashi, *Most Properties
are Undecidable for Transitive Tense Logics* (Section 2.1, pp. 191–192 (general frames,
valuations and validity))][chen2026tense] (not read; unverified). -/
@[expose] def relImage (R : W → W → Prop) (Y : Set W) : Set W := {x | ∃ y ∈ Y, R y x}

/-- **Preimage along a relation.** For a binary relation $R$ on a set $X$ and $Y \subseteq X$,
$R^{-1}[Y] = \{x \in X : Rxy \text{ for some } y \in Y\}$.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/`
`undecidable-modal-logics/decidability-of-properties-of-tense-logics/`
`general-frames-for-tense-logic.md`, which credits [Q. Chen and T. Takahashi, *Most Properties
are Undecidable for Transitive Tense Logics* (Section 2.1, pp. 191–192 (general frames,
valuations and validity))][chen2026tense] (not read; unverified). -/
@[expose] def relPreimage (R : W → W → Prop) (Y : Set W) : Set W := {x | ∃ y ∈ Y, R x y}

/-- **General frame.** A general frame is a triple $\mathbb F = (X, R, A)$ of a nonempty set
$X$, a binary relation $R$ on $X$ and a set $A$ of subsets of $X$ such that $\varnothing \in A$
and $A$ is closed under complement, finite intersection and finite union in $X$ and under the
maps $R[\cdot]$ and $R^{-1}[\cdot]$. Closure under finite intersections and unions is given here
by closure under binary ones, with $\varnothing \in A$ and $X = X \setminus \varnothing \in A$
for the empty ones; this encoding is introduced here.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/`
`undecidable-modal-logics/decidability-of-properties-of-tense-logics/`
`general-frames-for-tense-logic.md`, which credits [Q. Chen and T. Takahashi, *Most Properties
are Undecidable for Transitive Tense Logics* (Section 2.1, pp. 191–192 (general frames,
valuations and validity))][chen2026tense] (not read; unverified). -/
structure GeneralFrame where
  /-- The set $X$ of worlds. -/
  World : Type u
  /-- The set of worlds is nonempty. -/
  nonempty : Nonempty World
  /-- The relation $R$. -/
  rel : World → World → Prop
  /-- The admissible sets $A$. -/
  admissible : Set (Set World)
  /-- $\varnothing \in A$. -/
  empty_mem : ∅ ∈ admissible
  /-- $A$ is closed under complement. -/
  compl_mem : ∀ Y ∈ admissible, Yᶜ ∈ admissible
  /-- $A$ is closed under binary intersection. -/
  inter_mem : ∀ Y ∈ admissible, ∀ Z ∈ admissible, Y ∩ Z ∈ admissible
  /-- $A$ is closed under binary union. -/
  union_mem : ∀ Y ∈ admissible, ∀ Z ∈ admissible, Y ∪ Z ∈ admissible
  /-- $A$ is closed under $R[\cdot]$. -/
  image_mem : ∀ Y ∈ admissible, relImage rel Y ∈ admissible
  /-- $A$ is closed under $R^{-1}[\cdot]$. -/
  preimage_mem : ∀ Y ∈ admissible, relPreimage rel Y ∈ admissible

namespace GeneralFrame

variable (F : GeneralFrame.{u})

/-- **Valuation in a general frame.** A valuation in a general frame $\mathbb F = (X, R, A)$ is a
map $V$ from the propositional variables to $A$.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/`
`undecidable-modal-logics/decidability-of-properties-of-tense-logics/`
`general-frames-for-tense-logic.md`, which credits [Q. Chen and T. Takahashi, *Most Properties
are Undecidable for Transitive Tense Logics* (Section 2.1, pp. 191–192 (general frames,
valuations and validity))][chen2026tense] (not read; unverified). -/
abbrev Valuation := ℕ → F.admissible

/-- **Extension of a valuation.** A valuation $V$ in a general frame $\mathbb F = (X, R, A)$
extends to every tense formula by $V(\bot) = \varnothing$, $V(\neg\varphi) = X \setminus
V(\varphi)$, $V(\varphi \vee \psi) = V(\varphi) \cup V(\psi)$, $V(\Diamond\varphi) =
R^{-1}[V(\varphi)]$ and $V(\blacklozenge\varphi) = R[V(\varphi)]$, where $\Diamond$ looks along
$R$ and $\blacklozenge$ along its converse. The tense formulas used here take $\bot$, $\neg$,
$\vee$, $\Diamond$ and $\blacklozenge$ as primitive, with $\wedge$, $\to$, $\Box$ and
$\blacksquare$ as abbreviations, so the extension is given by the clauses for the primitives;
this encoding is introduced here.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/`
`undecidable-modal-logics/decidability-of-properties-of-tense-logics/`
`general-frames-for-tense-logic.md`, which credits [Q. Chen and T. Takahashi, *Most Properties
are Undecidable for Transitive Tense Logics* (Section 2.1, pp. 191–192 (general frames,
valuations and validity))][chen2026tense] (not read; unverified). -/
@[expose] def extension (V : F.Valuation) : Formula → Set F.World
  | .atom a => (V a).1
  | .false => ∅
  | .not p => (extension V p)ᶜ
  | .or p q => extension V p ∪ extension V q
  | .triangle .future ps => relPreimage F.rel (extension V (ps PUnit.unit))
  | .triangle .past ps => relImage F.rel (extension V (ps PUnit.unit))

/-- **Satisfaction in a general frame.** A point $x$ of a general frame satisfies a formula
$\varphi$ under a valuation $V$ if $x \in V(\varphi)$.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/`
`undecidable-modal-logics/decidability-of-properties-of-tense-logics/`
`general-frames-for-tense-logic.md`, which credits [Q. Chen and T. Takahashi, *Most Properties
are Undecidable for Transitive Tense Logics* (Section 2.1, pp. 191–192 (general frames,
valuations and validity))][chen2026tense] (not read; unverified). -/
@[expose] def Satisfies (V : F.Valuation) (x : F.World) (φ : Formula) : Prop :=
  x ∈ F.extension V φ

/-- **Validity in a general frame.** A formula $\varphi$ is valid in a general frame
$\mathbb F = (X, R, A)$, written $\mathbb F \models \varphi$, if $V(\varphi) = X$ for every
valuation $V$ in $\mathbb F$.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/`
`undecidable-modal-logics/decidability-of-properties-of-tense-logics/`
`general-frames-for-tense-logic.md`, which credits [Q. Chen and T. Takahashi, *Most Properties
are Undecidable for Transitive Tense Logics* (Section 2.1, pp. 191–192 (general frames,
valuations and validity))][chen2026tense] (not read; unverified). -/
@[expose] def Valid (φ : Formula) : Prop := ∀ V : F.Valuation, F.extension V φ = Set.univ

/-- **Validity of a set of formulas.** A set $\Sigma$ of formulas is valid in a general frame if
each of its members is.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/`
`undecidable-modal-logics/decidability-of-properties-of-tense-logics/`
`general-frames-for-tense-logic.md`, which credits [Q. Chen and T. Takahashi, *Most Properties
are Undecidable for Transitive Tense Logics* (Section 2.1, pp. 191–192 (general frames,
valuations and validity))][chen2026tense] (not read; unverified). -/
@[expose] def ValidSet (S : Set Formula) : Prop := ∀ φ ∈ S, F.Valid φ

end GeneralFrame

/-- **Kripke frame as a general frame.** A Kripke frame $(X, R)$ is the general frame
$(X, R, \mathcal P(X))$, in which every set of worlds is admissible.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/`
`undecidable-modal-logics/decidability-of-properties-of-tense-logics/`
`general-frames-for-tense-logic.md`, which credits [Q. Chen and T. Takahashi, *Most Properties
are Undecidable for Transitive Tense Logics* (Section 2.1, pp. 191–192 (general frames,
valuations and validity))][chen2026tense] (not read; unverified). -/
@[expose] def KripkeFrame.toGeneralFrame (F : KripkeFrame.{u}) : GeneralFrame.{u} where
  World := F.World
  nonempty := F.nonempty
  rel := F.rel
  admissible := Set.univ
  empty_mem := trivial
  compl_mem _ _ := trivial
  inter_mem _ _ _ _ := trivial
  union_mem _ _ _ _ := trivial
  image_mem _ _ := trivial
  preimage_mem _ _ := trivial

end Cslib.Modal.Tense
