/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# The quotient sheaf of a pre-relation

A pre-relation on a scheme $U$ over a scheme $S$ is a morphism of schemes $j : R \to U \times_S U$.
Its quotient sheaf $U/R$ is the coequalizer of the two maps $h_R \rightrightarrows h_U$ of the fppf
sheaves on $(\mathit{Sch}/S)_{fppf}$ that $R$ and $U$ represent. A group scheme acting on $U$
gives the pre-relation of the action, whose quotient sheaf is $U/G$.

## Main definitions

* `AlgebraicGeometry.PreRelationQuotientSheaf.quotientSheafOfPreRelation`: the quotient sheaf of a
  pre-relation, and the pre-relation of a group action.

## Implementation notes

The site $(\mathit{Sch}/S)_{fppf}$ is Mathlib's `Scheme.fppfTopology.over S` on `Over S`, and the
sheaves take values in the next universe, where the coequalizer exists.

## References

* [The Stacks project authors, *The Stacks Project* (Tag 02VG, Definition 39.20.1, with the
  coequalizer description that follows it; Tag 022P, Definition 39.3.1; Tag 0234, Lemma 39.16.1)
  (not read; unverified)][stacks-project]
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.PreRelationQuotientSheaf

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

-- Sheaves of sets on `(Sch/S)_fppf`, valued in the next universe so that coequalizers exist.
abbrev OverFppfSheaf (S : Scheme.{u}) :=
  Sheaf (Scheme.fppfTopology.{u}.over S) (Type (u + 1))

attribute [nolint docBlame] OverFppfSheaf

-- A pre-relation on a scheme `U` over `S`: a morphism of schemes `j : R → U ×_S U`.
structure PreRelation {S : Scheme.{u}} (U : Over S) where
  R : Scheme.{u}
  j : R ⟶ (U ⊗ U).left

attribute [nolint docBlame] PreRelation PreRelation.R PreRelation.j

namespace PreRelation

variable {S : Scheme.{u}} {U : Over S} (P : PreRelation U)

-- The scheme `R`, over `S` through `j`.
abbrev overR : Over S :=
  Over.mk (P.j ≫ (U ⊗ U).hom)

-- The morphism `t = pr₀ ∘ j : R → U` over `S`.
def t : P.overR ⟶ U :=
  Over.homMk (P.j ≫ (fst U U).left) (by simp)

-- The morphism `s = pr₁ ∘ j : R → U` over `S`.
def s : P.overR ⟶ U :=
  Over.homMk (P.j ≫ (snd U U).left) (by
    simp only [Over.mk_left, Over.mk_hom, Category.assoc, Over.w])

attribute [nolint docBlame] overR t s

-- The quotient sheaf `U/R`: the coequalizer of `h_R ⇉ h_U`, whose maps are induced by `s` and `t`.
def quotientSheaf : OverFppfSheaf S :=
  coequalizer ((Scheme.fppfTopology.{u}.over S).uliftYoneda.{u + 1}.map P.s)
    ((Scheme.fppfTopology.{u}.over S).uliftYoneda.{u + 1}.map P.t)

attribute [nolint docBlame] quotientSheaf

end PreRelation

-- The pre-relation of an action `a : G ×_S U → U` of a group scheme `G` over `S`:
-- `R = G ×_S U` with `t (g, u) = a (g, u)` and `s (g, u) = u`.
def actionPreRelation {S : Scheme.{u}} (G U : Over S) [GrpObj G] [ModObj G U] : PreRelation U where
  R := (G ⊗ U).left
  j := (lift (ModObj.smul (M := G) (X := U)) (snd G U)).left

attribute [nolint docBlame] actionPreRelation

/-- **Quotient sheaf of a pre-relation.** Let $S$ be a scheme and $U$ a scheme over $S$. A
pre-relation on $U$ over $S$ is a morphism of schemes $j \colon R \to U \times_S U$
(`PreRelation U`); one writes $j = (t, s)$, with $t = \mathrm{pr}_0 \circ j$ and
$s = \mathrm{pr}_1 \circ j$ (`PreRelation.t`, `PreRelation.s`). Write $h_U$ and $h_R$ for the fppf
sheaves on $(\mathit{Sch}/S)_{fppf}$ (sheaves on `Scheme.fppfTopology.over S`) represented by $U$
and by $R$, a scheme over $S$ through $j$ (`GrothendieckTopology.uliftYoneda`).

The **quotient sheaf** $U/R$ (`PreRelation.quotientSheaf`, the first component) is the sheaf for
which $h_R \rightrightarrows h_U \to U/R$, whose two parallel arrows are induced by $s$ and $t$, is
a coequalizer diagram in the category of fppf sheaves of sets on $(\mathit{Sch}/S)_{fppf}$.

If $(G, m)$ is a group scheme over $S$ (`GrpObj G`) acting on $U$ by $a \colon G \times_S U \to U$
(`ModObj G U`), the pre-relation of the action (`actionPreRelation G U`, the second component) is
$R = G \times_S U$ with $s(g, u) = u$ and $t(g, u) = a(g, u)$, and its quotient sheaf is written
$U/G$.

Source: [The Stacks project authors, *The Stacks Project* (Tag 02VG, Definition 39.20.1, with the
coequalizer description that follows it; Tag 022P, Definition 39.3.1, for pre-relations and the
notation j = (t, s); Tag 0234, Lemma 39.16.1, for the pre-relation of a group action)
(not read; unverified)][stacks-project]. -/
def quotientSheafOfPreRelation {S : Scheme.{u}} (U : Over S) :
    (PreRelation U → Sheaf (Scheme.fppfTopology.{u}.over S) (Type (u + 1))) ×
      ((G : Over S) → [GrpObj G] → [ModObj G U] → PreRelation U) :=
  ⟨PreRelation.quotientSheaf, fun G => actionPreRelation G U⟩

end AlgebraicGeometry.PreRelationQuotientSheaf
