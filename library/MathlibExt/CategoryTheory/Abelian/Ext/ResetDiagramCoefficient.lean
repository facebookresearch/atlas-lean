/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# An actual exact first-point reset diagram coefficient functor

The native discrete diagram construction sends an original object to itself at
false and to the native zero object at true. Its component maps are the original
map and zero. Native identity and zero-functor preservation, followed by the
native evaluation criterion, earn exactness rather than assuming it.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace CategoryTheory

universe u v

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- **The first-point reset coefficient uses the actual original object and native zero object.**
Fix abelian $C$ with category worlds $u,v$.
The actual $R:C\to(\mathrm{Discrete}(\mathrm{Bool})\to C)$ sends $X$ to the
native diagram $R(X)_{\mathrm{false}}=X$, $R(X)_{\mathrm{true}}=0$, and sends
$f$ to $(f,0)$. Native zero-object uniqueness proves the identity and composition
fields; no exactness outcome or expected reset map is supplied as a premise.

Source: derived here. -/
def firstPointResetFunctor : C ⥤ (Discrete Bool ⥤ C) where
  obj X := Discrete.functor (fun b : Bool => if b then (0 : C) else X)
  map {X Y} f := Discrete.natTrans (fun b => by
    cases b with
    | mk b =>
      cases b
      · exact f
      · exact (0 : (0 : C) ⟶ 0))
  map_id X := by
    apply NatTrans.ext
    funext b
    cases b with
    | mk b =>
      cases b
      · rfl
      · exact (isZero_zero C).eq_of_src _ _
  map_comp f g := by
    apply NatTrans.ext
    funext b
    cases b with
    | mk b =>
      cases b
      · rfl
      · exact (isZero_zero C).eq_of_src _ _

/-- **The actual first-point reset coefficient is additive.**
Fix abelian $C$ with category worlds $u,v$ and actual reset diagram coefficient
$R(X)=(X,0)$, $R(f)=(f,0)$ at the two discrete points.
Then $R(f+g)=R(f)+R(g)$: the false component is the original addition and the
true component is the native zero endomorphism of zero. No linearity or exactness
premise is assumed.

Source: derived here. -/
instance firstPointResetFunctor_additive : (firstPointResetFunctor C).Additive where
  map_add := by
    intro X Y f g
    apply NatTrans.ext
    funext b
    cases b with
    | mk b =>
      cases b
      · rfl
      · exact (isZero_zero C).eq_of_src _ _

/-- **The actual reset coefficient preserves every diagram shape.**
Fix abelian $C$ with category worlds $u,v$, the actual reset coefficient
$R(X)=(X,0)$, and arbitrary independent category $J$.
Both $J$-limits and $J$-colimits are preserved by $R$.
Evaluation at false is the identity functor; evaluation at true is an actual
zero functor and the native zero-functor theorem earns both preservation results.
The native evaluation criterion then earns preservation for the whole diagram
coefficient, without an assumed preservation result or comparison isomorphism.

Source: derived here. -/
lemma firstPointResetFunctor_preserves_shape {J : Type*} [Category J] :
    PreservesLimitsOfShape J (firstPointResetFunctor C) ∧
      PreservesColimitsOfShape J (firstPointResetFunctor C) := by
  have hzero : IsZero (firstPointResetFunctor C ⋙
      (evaluation (Discrete Bool) C).obj (Discrete.mk true)) := by
    rw [Functor.isZero_iff]
    intro X
    exact isZero_zero C
  constructor
  · apply preservesLimitsOfShape_of_evaluation
    intro b
    cases b with
    | mk b =>
      cases b
      · change PreservesLimitsOfShape J (𝟭 C)
        infer_instance
      · exact Functor.preservesLimitsOfShape_of_isZero _ hzero J
  · apply preservesColimitsOfShape_of_evaluation
    intro b
    cases b with
    | mk b =>
      cases b
      · change PreservesColimitsOfShape J (𝟭 C)
        infer_instance
      · exact Functor.preservesColimitsOfShape_of_isZero _ hzero J

/-- **The actual reset coefficient preserves finite limits and finite colimits.**
Fix abelian $C$ with category worlds $u,v$ and the actual native reset diagram
coefficient $R(X)=(X,0)$.
The two-point evaluation proof earns preservation of every finite shape, hence
$R$ is exact in the native finite-limit/finite-colimit sense. No exactness outcome,
fullness or mapped projectivity is supplied as an assumption.

Source: derived here. -/
lemma firstPointResetFunctor_preserves_finite :
    PreservesFiniteLimits (firstPointResetFunctor C) ∧
      PreservesFiniteColimits (firstPointResetFunctor C) := by
  refine ⟨⟨fun J _ _ => ?_⟩, ⟨fun J _ _ => ?_⟩⟩
  · exact (firstPointResetFunctor_preserves_shape (C := C) (J := J)).1
  · exact (firstPointResetFunctor_preserves_shape (C := C) (J := J)).2

/-- **The actual constant diagram coefficient projects naturally onto its first-point reset.**
Fix abelian $C$ with category worlds $u,v$, the native two-point constant
coefficient $F=\operatorname{const}_{\mathrm{Discrete}(\mathrm{Bool})}$ and the
actual reset coefficient $R(X)=(X,0)$.
The natural $\tau:F\to R$ has components $\tau_{X,\mathrm{false}}=\mathrm{id}_X$
and $\tau_{X,\mathrm{true}}=0:X\to0$.
The false naturality square is the original identity equation; the true square
is the actual zero-composition equation. No invertibility or expected map is assumed.

Source: derived here. -/
def firstPointResetProjection : Functor.const (Discrete Bool) ⟶ firstPointResetFunctor C where
  app X := Discrete.natTrans (fun b => by
    cases b with
    | mk b =>
      cases b
      · exact 𝟙 X
      · exact (0 : X ⟶ (0 : C)))
  naturality {X Y} f := by
    apply NatTrans.ext
    funext b
    cases b with
    | mk b =>
      cases b
      · change f ≫ 𝟙 Y = 𝟙 X ≫ f
        simp only [Category.comp_id, Category.id_comp]
      · change f ≫ (0 : Y ⟶ (0 : C)) = (0 : X ⟶ (0 : C)) ≫ 0
        simp only [comp_zero, zero_comp]

/-- **The actual reset diagram coefficient includes naturally into the constant diagram.**
Fix abelian $C$ with category worlds $u,v$, native constant two-point $F$ and
actual reset $R(X)=(X,0)$.
The natural $s:R\to F$ has components $s_{X,\mathrm{false}}=\mathrm{id}_X$ and
$s_{X,\mathrm{true}}=0:0\to X$.
The original false identity square and true zero-composition square prove
naturality. No fullness, expected section or model comparison is assumed.

Source: derived here. -/
def firstPointResetInclusion : firstPointResetFunctor C ⟶ Functor.const (Discrete Bool) where
  app X := Discrete.natTrans (fun b => by
    cases b with
    | mk b =>
      cases b
      · exact 𝟙 X
      · exact (0 : (0 : C) ⟶ X))
  naturality {X Y} f := by
    apply NatTrans.ext
    funext b
    cases b with
    | mk b =>
      cases b
      · change f ≫ 𝟙 Y = 𝟙 X ≫ f
        simp only [Category.comp_id, Category.id_comp]
      · change (0 : (0 : C) ⟶ 0) ≫ (0 : (0 : C) ⟶ Y) = (0 : (0 : C) ⟶ X) ≫ f
        simp only [comp_zero, zero_comp]

/-- **The actual reset coefficient is a natural retract of the native constant coefficient.**
Fix abelian $C$ with category worlds $u,v$, native two-point constant $F$,
actual reset $R(X)=(X,0)$, and the actual component maps
$s:R\to F$ and $\tau:F\to R$ with false component identity and true component zero.
Then $s;\tau=\mathrm{id}_R$. The false equation is identity composition; the
true equation is equality of the two endomorphisms of the actual zero object.
No desired retraction equation or inverse for $\tau$ is supplied as a premise.

Source: derived here. -/
lemma firstPointResetInclusion_projection :
    firstPointResetInclusion C ≫ firstPointResetProjection C = 𝟙 (firstPointResetFunctor C) := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext b
  cases b with
  | mk b =>
    cases b
    · change (𝟙 X) ≫ 𝟙 X = 𝟙 X
      simp only [Category.comp_id]
    · exact (isZero_zero C).eq_of_src _ _

/-- **The actual reset projection is noninvertible on every nonzero original object.**
Fix abelian $C$ with category worlds $u,v$, actual $X:C$ with
$\neg\mathrm{IsZero}(X)$, native two-point constant $F$ and actual reset $R(X)=(X,0)$.
The actual projection $\tau_X:F(X)\to R(X)$ is not an isomorphism.
Evaluation at true sends it to $0:X\to0$. If that map were invertible, it would
be monic; cancellation against it makes $\mathrm{id}_X=0$, contradicting the
actual nonzero-object hypothesis. No noninvertibility outcome is assumed.

Source: derived here. -/
lemma firstPointResetProjection_not_isIso {X : C} (hX : ¬ IsZero X) :
    ¬ IsIso ((firstPointResetProjection C).app X) := by
  intro h
  letI : IsIso ((firstPointResetProjection C).app X) := h
  haveI : IsIso (0 : X ⟶ (0 : C)) :=
    inferInstanceAs (IsIso (((evaluation (Discrete Bool) C).obj (Discrete.mk true)).map
      ((firstPointResetProjection C).app X)))
  have hz : (𝟙 X) = (0 : X ⟶ X) := by
    apply (cancel_mono (0 : X ⟶ (0 : C))).1
    simp only [comp_zero]
  exact hX ((IsZero.iff_id_eq_zero).2 hz)

end CategoryTheory
