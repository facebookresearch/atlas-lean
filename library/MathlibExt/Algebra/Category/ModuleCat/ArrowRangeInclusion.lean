/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowKernelQuotientRange
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# The actual range inclusion as a natural transformation

For a module arrow f : M → N, its literal range has the native subtype
map into the actual target N. These maps are natural under actual arrow
squares, and every component is monic by injectivity of the native subtype.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace ModuleCat

universe u v
variable (R : Type u) [Ring R]

/-- **The actual range inclusion is natural in module-arrow squares.**
For $R$ a ring and $f:M\to_R N$, the component is the original subtype
$\operatorname{range}f\to_R N$. For $\alpha:f\to g$, naturality retains the
actual target map $\alpha.right$, with no coefficient-map invertibility premise.

Source: derived here.
-/
def actualArrowRangeInclusion :
    (actualArrowRangeFunctor R : Arrow (ModuleCat.{v} R) ⥤ ModuleCat.{v} R) ⟶
      (Arrow.rightFunc : Arrow (ModuleCat.{v} R) ⥤ ModuleCat.{v} R) where
  app f := ModuleCat.ofHom f.hom.hom.range.subtype
  naturality {f g} α := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- **The range inclusion component is the original native subtype map.**
For an actual module arrow $f:M\to_R N$, the component of the natural
range inclusion is $\operatorname{range}f\hookrightarrow N$.

Source: derived here.
-/
@[simp]
theorem actualArrowRangeInclusion_app (f : Arrow (ModuleCat.{v} R)) :
    (actualArrowRangeInclusion R).app f = ModuleCat.ofHom f.hom.hom.range.subtype := rfl

/-- **Every original range inclusion is monic.**
For $f:M\to_R N$ over any ring $R$, the natural inclusion component is
monic because the native subtype on $\operatorname{range}f$ is injective.

Source: derived here.
-/
instance actualArrowRangeInclusion_mono (f : Arrow (ModuleCat.{v} R)) :
    Mono ((actualArrowRangeInclusion R).app f) :=
  (ModuleCat.mono_iff_injective _).2 Subtype.val_injective

end ModuleCat
