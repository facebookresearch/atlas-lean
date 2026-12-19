/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtTransfer

/-!
# Degree-zero native transfer is the actual adjunction hom equivalence

Native degree-zero Ext identifies with original morphisms. Under an actual
adjunction, the source-unit transfer followed by the identity target map is
therefore bijective in degree zero. This uses the native hom equivalence and
does not require exactness of the left source functor. Higher transfer
injectivity is a separate question, as the nonexact scalar-extension clients show.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Abelian.Ext

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (adj : F ⊣ G)

/-- **The native degree-zero source-unit transfer is the actual adjunction morphism readout.**
Let $C,D$ be abelian with independent category and Ext worlds, let $F:C\to D$
be arbitrary, let $G:D\to C$ be exact additive and fix an actual $F\dashv G$.
For original $X$, coefficient target $Z$ and actual morphism $f:FX\to Z$,
the degree-zero transfer of $[f]$ to $GZ$ equals
$[\operatorname{homEquiv}_{X,Z}(f)]$.
The native original hom-equivalence/unit equation gives this characteristic,
without an exactness or fullness premise on $F$.

Source: derived here. -/
lemma unitSourceExtTransfer_adjunction_mk₀ {X : C} {Z : D}
    (f : F.obj X ⟶ Z) :
    unitSourceExtTransfer F G adj.unit (𝟙 (G.obj Z)) 0 (mk₀ f) =
      mk₀ ((adj.homEquiv X Z) f) := by
  rw [unitSourceExtTransfer_mk₀, Category.comp_id, adj.homEquiv_unit]

/-- **The actual native source-unit transfer is bijective in degree zero.**
Let $C,D,F,G$ have the original hypotheses with only $G$ exact additive and
fix an actual adjunction $F\dashv G$.
For every original $X$ and coefficient target $Z$, the actual map
$\operatorname{Ext}^0_D(FX,Z)\to\operatorname{Ext}^0_C(X,GZ)$ is bijective.
Native degree-zero morphism representatives and the original adjunction hom
equivalence prove both directions; no new Ext-group isomorphism is constructed.
The category and Ext worlds remain independent.

Source: derived here. -/
lemma unitSourceExtTransfer_adjunction_degree_zero_bijective (X : C) (Z : D) :
    Function.Bijective (unitSourceExtTransfer F G adj.unit (𝟙 (G.obj Z)) 0 :
      Ext.{wD} (F.obj X) Z 0 →+ Ext.{wC} X (G.obj Z) 0) := by
  constructor
  · intro a b h
    obtain ⟨f, rfl⟩ := (mk₀_bijective (F.obj X) Z).2 a
    obtain ⟨g, rfl⟩ := (mk₀_bijective (F.obj X) Z).2 b
    rw [unitSourceExtTransfer_adjunction_mk₀ F G adj,
      unitSourceExtTransfer_adjunction_mk₀ F G adj] at h
    have he : (adj.homEquiv X Z) f = (adj.homEquiv X Z) g :=
      (mk₀_bijective X (G.obj Z)).1 h
    exact congrArg mk₀ ((adj.homEquiv X Z).injective he)
  · intro a
    obtain ⟨f, rfl⟩ := (mk₀_bijective X (G.obj Z)).2 a
    refine ⟨mk₀ ((adj.homEquiv X Z).symm f), ?_⟩
    rw [unitSourceExtTransfer_adjunction_mk₀ F G adj, Equiv.apply_symm_apply]

end CategoryTheory.Abelian.Ext
