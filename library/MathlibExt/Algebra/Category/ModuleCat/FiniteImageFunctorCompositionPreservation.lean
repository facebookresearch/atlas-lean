/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Composing structural finite-image preservation hypotheses

If F and G preserve all finite cospan limits and span colimits in their
respective module categories, their composite does too. Native diagram
isomorphisms identify each mapped diagram with its canonical cospan/span,
and native composition of preservation supplies the result.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u u' u'' v w w'
variable {R : Type u} {S : Type u'} {T : Type u''} [Ring R] [Ring S] [Ring T]
  (F : ModuleCat.{v} T ⥤ ModuleCat.{w} S)
  (G : ModuleCat.{w} S ⥤ ModuleCat.{w'} R)
  [∀ {X Y Z : ModuleCat.{v} T} (f : X ⟶ Z) (g : Y ⟶ Z), PreservesLimit (cospan f g) F]
  [∀ {X Y Z : ModuleCat.{v} T} (f : X ⟶ Y) (g : X ⟶ Z), PreservesColimit (span f g) F]
  [∀ {X Y Z : ModuleCat.{w} S} (f : X ⟶ Z) (g : Y ⟶ Z), PreservesLimit (cospan f g) G]
  [∀ {X Y Z : ModuleCat.{w} S} (f : X ⟶ Y) (g : X ⟶ Z), PreservesColimit (span f g) G]

/-- **Structural preservation of finite cospan limits is closed under composition.**
For rings $T,S,R$ and actual composable $F,G$ preserving the displayed cospan
limits, the mapped original diagram is naturally isomorphic to a canonical
cospan. Thus $G\circ F$ preserves each original cospan limit, with no extra
composite preservation input.

Fix rings $T,S,R$ and composable $F:\mathsf{Mod}_T^v\to\mathsf{Mod}_S^w$,
$G:\mathsf{Mod}_S^w\to\mathsf{Mod}_R^{w'}$. Each preserves every cospan limit and span colimit
in its source module category; the displayed original cospan or span is fixed before mapping.

Source: derived here.
-/
noncomputable instance actualComposite_preservesCospan
    {X Y Z : ModuleCat.{v} T} (f : X ⟶ Z) (g : Y ⟶ Z) :
    PreservesLimit (cospan f g) (F ⋙ G) := by
  let K := cospan f g ⋙ F
  letI : PreservesLimit K G :=
    preservesLimit_of_iso_diagram G (diagramIsoCospan K).symm
  infer_instance

/-- **Structural preservation of finite span colimits is closed under composition.**
For the same actual functors, the mapped original span is naturally isomorphic
to a canonical span. Native composition therefore makes $G\circ F$ preserve
the original span colimit, without an extra outcome hypothesis.

Fix rings $T,S,R$ and composable $F:\mathsf{Mod}_T^v\to\mathsf{Mod}_S^w$,
$G:\mathsf{Mod}_S^w\to\mathsf{Mod}_R^{w'}$. Each preserves every cospan limit and span colimit
in its source module category; the displayed original cospan or span is fixed before mapping.

Source: derived here.
-/
noncomputable instance actualComposite_preservesSpan
    {X Y Z : ModuleCat.{v} T} (f : X ⟶ Y) (g : X ⟶ Z) :
    PreservesColimit (span f g) (F ⋙ G) := by
  let K := span f g ⋙ F
  letI : PreservesColimit K G :=
    preservesColimit_of_iso_diagram G (diagramIsoSpan K).symm
  infer_instance

end ModuleCat
