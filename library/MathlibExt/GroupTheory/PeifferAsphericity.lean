/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Peiffer asphericity of a presentation

For a list of relators in a free group, an identity among the relators is a finite sequence of
conjugates of relators and of their inverses whose product is the identity
(`IsIdentityAmongRelators`). A Peiffer move (`PeifferMove`) exchanges two adjacent terms while
conjugating one of them, deletes two adjacent terms whose product is the identity, or inserts two
adjacent conjugates of relators or of their inverses whose product is the identity. The
presentation is Peiffer aspherical (`IsPeifferAspherical`) when Peiffer moves reduce every
identity among its relators to the empty sequence.

Conventions: the letters form any type `α`, and the free group on them is Mathlib's `FreeGroup α`,
whose elements are the reduced words; the relators form a list.
-/

public section

namespace MathlibExt.GroupTheory.PeifferAsphericity

variable {α : Type*}

/-- **Conjugate of a relator or of its inverse.** Let $F$ be the free group on a set of letters
and let $R_1, \dots, R_m$ be elements of $F$, the relators. An element $x$ of $F$ is a conjugate of
a relator or of its inverse if $x = g^{-1} R_j g$ or $x = g^{-1} R_j^{-1} g$ for some $g$ in $F$ and
some $j$ with $1 \le j \le m$. When there are no relators ($m = 0$), no element is such a
conjugate.

The Lean form is introduced here.

Source: as defined on the repository page [Peiffer asphericity of a finite presentation](https://github.com/facebookresearch/atlas-lean/blob/f1298ca5179986123bb3caa7a376fb2369518357/graph/roadmap/GroupTheory/presentations-and-decision-problems/conjugacy-order-and-power-problems/conjugacy-problem-in-group-extensions/peiffer-aspherical-presentation.md),
which credits [O. Bogopolski and E. Ventura, *A recursive presentation for Mihailova's subgroup*
(arXiv:0810.0690v1, Section 2, pp. 2–3, Definition 2.1 and the preceding definitions of identities
and moves)][bogopolski2010mihailova] (not read; unverified). -/
def IsRelatorConjugate (R : List (FreeGroup α)) (x : FreeGroup α) : Prop :=
  ∃ g : FreeGroup α, ∃ r ∈ R, x = g⁻¹ * r * g ∨ x = g⁻¹ * r⁻¹ * g

/-- **Identity among relators.** Let $F$ be the free group on a set of letters and let
$R_1, \dots, R_m$ be elements of $F$, the relators. An identity among the relators is a finite
sequence $(x_1, \dots, x_k)$ of elements of $F$, each of the form $g^{-1} R_j g$ or
$g^{-1} R_j^{-1} g$ with $g$ in $F$ and $1 \le j \le m$, whose product $x_1 x_2 \cdots x_k$ in this
order is the identity of $F$. The empty sequence ($k = 0$) is an identity among any relators.

The Lean form is introduced here.

Source: as defined on the repository page [Peiffer asphericity of a finite presentation](https://github.com/facebookresearch/atlas-lean/blob/f1298ca5179986123bb3caa7a376fb2369518357/graph/roadmap/GroupTheory/presentations-and-decision-problems/conjugacy-order-and-power-problems/conjugacy-problem-in-group-extensions/peiffer-aspherical-presentation.md),
which credits [O. Bogopolski and E. Ventura, *A recursive presentation for Mihailova's subgroup*
(arXiv:0810.0690v1, Section 2, pp. 2–3, Definition 2.1 and the preceding definitions of identities
and moves)][bogopolski2010mihailova] (not read; unverified). -/
def IsIdentityAmongRelators (R : List (FreeGroup α)) (l : List (FreeGroup α)) : Prop :=
  (∀ x ∈ l, IsRelatorConjugate R x) ∧ l.prod = 1

/-- **Peiffer move.** Let $F$ be the free group on a set of letters and let $R_1, \dots, R_m$ be
elements of $F$, the relators. A Peiffer move changes a finite sequence of elements of $F$ in one
of three ways: it replaces two adjacent terms $s, t$ by the two terms $t, t^{-1} s t$; it deletes
two adjacent terms $s, t$ with $s t = 1$; or it inserts, at any position, two adjacent terms
$s, t$ with $s t = 1$, each of the form $g^{-1} R_j g$ or $g^{-1} R_j^{-1} g$ with $g$ in $F$ and
$1 \le j \le m$.

The Lean form is introduced here.

Source: as defined on the repository page [Peiffer asphericity of a finite presentation](https://github.com/facebookresearch/atlas-lean/blob/f1298ca5179986123bb3caa7a376fb2369518357/graph/roadmap/GroupTheory/presentations-and-decision-problems/conjugacy-order-and-power-problems/conjugacy-problem-in-group-extensions/peiffer-aspherical-presentation.md),
which credits [O. Bogopolski and E. Ventura, *A recursive presentation for Mihailova's subgroup*
(arXiv:0810.0690v1, Section 2, pp. 2–3, Definition 2.1 and the preceding definitions of identities
and moves)][bogopolski2010mihailova] (not read; unverified). -/
inductive PeifferMove (R : List (FreeGroup α)) : List (FreeGroup α) → List (FreeGroup α) → Prop
  /-- Replace two adjacent terms $s, t$ by $t, t^{-1} s t$. -/
  | exchange (l₁ l₂ : List (FreeGroup α)) (s t : FreeGroup α) :
      PeifferMove R (l₁ ++ s :: t :: l₂) (l₁ ++ t :: (t⁻¹ * s * t) :: l₂)
  /-- Delete two adjacent terms $s, t$ with $s t = 1$. -/
  | delete (l₁ l₂ : List (FreeGroup α)) (s t : FreeGroup α) (h : s * t = 1) :
      PeifferMove R (l₁ ++ s :: t :: l₂) (l₁ ++ l₂)
  /-- Insert two adjacent terms $s, t$ with $s t = 1$, each a conjugate of a relator or of its
  inverse. -/
  | insert (l₁ l₂ : List (FreeGroup α)) (s t : FreeGroup α) (hs : IsRelatorConjugate R s)
      (ht : IsRelatorConjugate R t) (h : s * t = 1) :
      PeifferMove R (l₁ ++ l₂) (l₁ ++ s :: t :: l₂)

/-- **Peiffer asphericity of a finite presentation.** Let $F$ be the free group on a set of
letters, and let $R_1, \dots, R_m$ ($m \ge 0$) be elements of $F$, the relators, presenting the
quotient of $F$ by the smallest normal subgroup containing them. The presentation is Peiffer
aspherical if every identity among the relators, that is, every finite sequence of elements of the
form $g^{-1} R_j g$ or $g^{-1} R_j^{-1} g$ ($g$ in $F$, $1 \le j \le m$) whose product in order is
the identity, can be changed into the empty sequence by finitely many Peiffer moves: replacing two
adjacent terms $s, t$ by $t, t^{-1} s t$, deleting two adjacent terms $s, t$ with $s t = 1$, or
inserting, at any position, two adjacent terms $s, t$ of that form with $s t = 1$.

The definition does not need $n \ge 2$ letters: it applies to the free group on any set of
letters. The Lean form is introduced here.

Source: as defined on the repository page [Peiffer asphericity of a finite presentation](https://github.com/facebookresearch/atlas-lean/blob/f1298ca5179986123bb3caa7a376fb2369518357/graph/roadmap/GroupTheory/presentations-and-decision-problems/conjugacy-order-and-power-problems/conjugacy-problem-in-group-extensions/peiffer-aspherical-presentation.md),
which credits [O. Bogopolski and E. Ventura, *A recursive presentation for Mihailova's subgroup*
(arXiv:0810.0690v1, Section 2, pp. 2–3, Definition 2.1 and the preceding definitions of identities
and moves)][bogopolski2010mihailova] (not read; unverified). -/
def IsPeifferAspherical (R : List (FreeGroup α)) : Prop :=
  ∀ l, IsIdentityAmongRelators R l → Relation.ReflTransGen (PeifferMove R) l []

/-- **Conjugates of a relator or of its inverse, unfolded.** Let $F$ be the free group on a set of
letters and let $R_1, \dots, R_m$ be elements of $F$, the relators. An element $x$ of $F$ is a
conjugate of a relator or of its inverse exactly when $x = g^{-1} R_j g$ or
$x = g^{-1} R_j^{-1} g$ for some $g$ in $F$ and some $j$ with $1 \le j \le m$.

Source: Derived here from the [Peiffer asphericity of a finite presentation](https://github.com/facebookresearch/atlas-lean/blob/f1298ca5179986123bb3caa7a376fb2369518357/graph/roadmap/GroupTheory/presentations-and-decision-problems/conjugacy-order-and-power-problems/conjugacy-problem-in-group-extensions/peiffer-aspherical-presentation.md). -/
theorem isRelatorConjugate_iff {R : List (FreeGroup α)} {x : FreeGroup α} :
    IsRelatorConjugate R x ↔ ∃ g : FreeGroup α, ∃ r ∈ R, x = g⁻¹ * r * g ∨ x = g⁻¹ * r⁻¹ * g :=
  Iff.rfl

/-- **Identities among relators, unfolded.** Let $F$ be the free group on a set of letters and let
$R_1, \dots, R_m$ be elements of $F$, the relators. A finite sequence $(x_1, \dots, x_k)$ of
elements of $F$ is an identity among the relators exactly when every $x_i$ is a conjugate of a
relator or of its inverse and $x_1 x_2 \cdots x_k = 1$.

Source: Derived here from the [Peiffer asphericity of a finite presentation](https://github.com/facebookresearch/atlas-lean/blob/f1298ca5179986123bb3caa7a376fb2369518357/graph/roadmap/GroupTheory/presentations-and-decision-problems/conjugacy-order-and-power-problems/conjugacy-problem-in-group-extensions/peiffer-aspherical-presentation.md). -/
theorem isIdentityAmongRelators_iff {R l : List (FreeGroup α)} :
    IsIdentityAmongRelators R l ↔ (∀ x ∈ l, IsRelatorConjugate R x) ∧ l.prod = 1 :=
  Iff.rfl

-- Each Peiffer move keeps the product of the sequence.
theorem PeifferMove.prod_eq {R l l' : List (FreeGroup α)} (h : PeifferMove R l l') :
    l'.prod = l.prod := by
  cases h with
  | exchange l₁ l₂ s t => simp [List.prod_append, mul_assoc]
  | delete l₁ l₂ s t h =>
    rw [List.prod_append, List.prod_append, List.prod_cons, List.prod_cons, ← mul_assoc s, h,
      one_mul]
  | insert l₁ l₂ s t _ _ h =>
    rw [List.prod_append, List.prod_append, List.prod_cons, List.prod_cons, ← mul_assoc s, h,
      one_mul]

-- A presentation without relators is Peiffer aspherical: its only identity is the empty sequence.
theorem isPeifferAspherical_nil : IsPeifferAspherical ([] : List (FreeGroup α)) := by
  intro l hl
  cases l with
  | nil => exact Relation.ReflTransGen.refl
  | cons x l =>
    obtain ⟨g, r, hr, -⟩ :=
      isRelatorConjugate_iff.1 ((isIdentityAmongRelators_iff.1 hl).1 x (by simp))
    simp at hr

end MathlibExt.GroupTheory.PeifferAsphericity
