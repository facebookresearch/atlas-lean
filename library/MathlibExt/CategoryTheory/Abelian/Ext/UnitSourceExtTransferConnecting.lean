/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtTransfer
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Native connecting maps commute with exact-return source-unit transfer

The coefficient short exact sequence belongs to the target category. The exact
return functor maps that actual sequence, and source-unit transfer commutes
with its native covariant Ext connecting map. An actual map from the returned
row to an original row gives a second compatible connecting map. The source
functor need not preserve the coefficient sequence or be exact.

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
  (η : 𝟭 C ⟶ F ⋙ G)

/-- **The actual native source-unit transfer commutes with a coefficient connecting map.**
Let $C,D$ be abelian with independent category and Ext worlds, let $F:C\to D$
be arbitrary, let $G:D\to C$ be exact additive and let
$\eta:\mathrm{id}_C\to GF$ be an actual natural map.
For an actual coefficient short exact $T$ in $D$, original $X$, $n+1=n'$
and $a\in\operatorname{Ext}^n_D(FX,T_3)$, transfer of $a;[T]$ equals transfer
of $a$ followed by the actual native $G$-image of $[T]$.
The coefficient row is an actual short exact sequence; no exactness of $F$
or expected connecting square is assumed.

Source: derived here. -/
lemma unitSourceExtTransfer_coefficient_connecting {T : ShortComplex D}
    (hT : T.ShortExact) (X : C) (n n' : ℕ) (h : n + 1 = n')
    (a : Ext.{wD} (F.obj X) T.X₃ n) :
    unitSourceExtTransfer F G η (𝟙 (G.obj T.X₁)) n' (a.comp hT.extClass h) =
      (unitSourceExtTransfer F G η (𝟙 (G.obj T.X₃)) n a).comp
        (hT.extClass.mapExactFunctor G) h := by
  change ((mk₀ (η.app X)).comp ((a.comp hT.extClass h).mapExactFunctor G)
      (zero_add n')).comp (mk₀ (𝟙 (G.obj T.X₁))) (add_zero n') =
    (((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
      (mk₀ (𝟙 (G.obj T.X₃))) (add_zero n)).comp (hT.extClass.mapExactFunctor G) h
  simp only [comp_mk₀_id, mapExactFunctor_comp G]
  rw [← comp_assoc (mk₀ (η.app X)) (a.mapExactFunctor G) (hT.extClass.mapExactFunctor G)
    (zero_add n) h (by simpa only [zero_add] using h)]

/-- **An actual returned-row morphism gives original connecting compatibility.**
Let $C,D,F,G,\eta$ have the original hypotheses with only $G$ exact additive.
Fix an actual coefficient short exact $T$ in $D$, an original short exact $S$
in $C$, and an actual original row map $\varphi:G(T)\to S$.
For original $X$, $n+1=n'$ and $a\in\operatorname{Ext}^n_D(FX,T_3)$,
transfer of $a;[T]$ through $\varphi_1$ equals transfer through $\varphi_3$,
followed by $[S]$. Native Ext-class naturality of the actual row map proves
this original connecting square without an exactness hypothesis on $F$.

Source: derived here. -/
lemma unitSourceExtTransfer_original_row_connecting
    {T : ShortComplex D} (hT : T.ShortExact)
    {S : ShortComplex C} (hS : S.ShortExact)
    (φ : T.map G ⟶ S) (X : C) (n n' : ℕ) (h : n + 1 = n')
    (a : Ext.{wD} (F.obj X) T.X₃ n) :
    unitSourceExtTransfer F G η φ.τ₁ n' (a.comp hT.extClass h) =
      (unitSourceExtTransfer F G η φ.τ₃ n a).comp hS.extClass h := by
  have hφ : (hT.extClass.mapExactFunctor G).comp (mk₀ φ.τ₁) (add_zero 1) =
      (mk₀ φ.τ₃).comp hS.extClass (zero_add 1) := by
    simpa only [mapExactFunctor_extClass G] using
      ShortComplex.ShortExact.extClass_naturality (hT.map_of_exact G) hS φ
  change ((mk₀ (η.app X)).comp ((a.comp hT.extClass h).mapExactFunctor G)
      (zero_add n')).comp (mk₀ φ.τ₁) (add_zero n') =
    (((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
      (mk₀ φ.τ₃) (add_zero n)).comp hS.extClass h
  rw [mapExactFunctor_comp G,
    ← comp_assoc (mk₀ (η.app X)) (a.mapExactFunctor G) (hT.extClass.mapExactFunctor G)
      (zero_add n) h (by simpa only [zero_add] using h),
    comp_assoc_of_third_deg_zero, hφ, ← comp_assoc_of_second_deg_zero]

end CategoryTheory.Abelian.Ext
