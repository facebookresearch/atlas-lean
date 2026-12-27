/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Category.FGModuleCat.Prod.Components
public import MathlibExt.Algebra.Category.ModuleCat.Prod.FstAdjunctions
public import MathlibExt.Algebra.Category.ModuleCat.Prod.SndAdjunctions
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import MathlibExt.CategoryTheory.ExactCategory.ExactFunctor

/-!
# Exactness of product component functors on `FGModuleCat`

For product rings `R × S`, the lifted component functors
`eComponentFunctorFG` and `fComponentFunctorFG` are additive and preserve
finite (co)limits. Finite-colimit preservation is unconditional via the
`forget₂` comparison iso and its reflection. Finite-limit preservation
requires `IsNoetherianRing` hypotheses for the source product to supply the
abelian exact structure on `FGModuleCat`. Exactness is then
`IsExact ↔ PreservesFiniteLimits ∧ PreservesFiniteColimits`.

This provides the exact inputs for the `G₀` product decomposition.
-/

@[expose] public section

open CategoryTheory Limits

universe v uR uS

namespace ProdIdempotent

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S]

-- Finite-colimit preservation for the composite `forget₂ ⋙ eComponent`.
private theorem forget₂_eComponent_preservesFiniteColimits :
    PreservesFiniteColimits
      (forget₂ (FGModuleCat.{v} (R × S)) (ModuleCat.{v} (R × S)) ⋙
        eComponentFunctor (R := R) (S := S)) :=
  comp_preservesFiniteColimits _ _

-- Finite-colimit preservation for the composite `forget₂ ⋙ fComponent`.
private theorem forget₂_fComponent_preservesFiniteColimits :
    PreservesFiniteColimits
      (forget₂ (FGModuleCat.{v} (R × S)) (ModuleCat.{v} (R × S)) ⋙
        fComponentFunctor (R := R) (S := S)) :=
  comp_preservesFiniteColimits _ _

-- Transport to `eComponentFG ⋙ forget₂` via the comparison iso.
private theorem eComponentFG_comp_forget₂_preservesFiniteColimits :
    PreservesFiniteColimits
      (eComponentFunctorFG (R := R) (S := S) ⋙
        forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)) :=
  @preservesFiniteColimits_of_natIso _ _ _ _ _ _
    (eComponentFunctorFG_comp_forget₂Iso (R := R) (S := S)).symm
    forget₂_eComponent_preservesFiniteColimits

private theorem fComponentFG_comp_forget₂_preservesFiniteColimits :
    PreservesFiniteColimits
      (fComponentFunctorFG (R := R) (S := S) ⋙
        forget₂ (FGModuleCat.{v} S) (ModuleCat.{v} S)) :=
  @preservesFiniteColimits_of_natIso _ _ _ _ _ _
    (fComponentFunctorFG_comp_forget₂Iso (R := R) (S := S)).symm
    forget₂_fComponent_preservesFiniteColimits

/-- `eComponentFunctorFG` preserves finite colimits unconditionally. -/
instance eComponentFunctorFG_preservesFiniteColimits :
    PreservesFiniteColimits
      (eComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _) :=
  @preservesFiniteColimits_of_reflects_of_preserves _ _ _ _ _ _
    eComponentFunctorFG
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))
    eComponentFG_comp_forget₂_preservesFiniteColimits
    inferInstance

/-- `fComponentFunctorFG` preserves finite colimits unconditionally. -/
instance fComponentFunctorFG_preservesFiniteColimits :
    PreservesFiniteColimits
      (fComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _) :=
  @preservesFiniteColimits_of_reflects_of_preserves _ _ _ _ _ _
    fComponentFunctorFG
    (forget₂ (FGModuleCat.{v} S) (ModuleCat.{v} S))
    fComponentFG_comp_forget₂_preservesFiniteColimits
    inferInstance

section Noetherian

variable [IsNoetherianRing R] [IsNoetherianRing S]

-- Finite-limit preservation for composites, under noetherianity of the source product.
private theorem forget₂_eComponent_preservesFiniteLimits :
    PreservesFiniteLimits
      (forget₂ (FGModuleCat.{v} (R × S)) (ModuleCat.{v} (R × S)) ⋙
        eComponentFunctor (R := R) (S := S)) :=
  comp_preservesFiniteLimits _ _

private theorem forget₂_fComponent_preservesFiniteLimits :
    PreservesFiniteLimits
      (forget₂ (FGModuleCat.{v} (R × S)) (ModuleCat.{v} (R × S)) ⋙
        fComponentFunctor (R := R) (S := S)) :=
  comp_preservesFiniteLimits _ _

private theorem eComponentFG_comp_forget₂_preservesFiniteLimits :
    PreservesFiniteLimits
      (eComponentFunctorFG (R := R) (S := S) ⋙
        forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)) :=
  @preservesFiniteLimits_of_natIso _ _ _ _ _ _
    (eComponentFunctorFG_comp_forget₂Iso (R := R) (S := S)).symm
    forget₂_eComponent_preservesFiniteLimits

private theorem fComponentFG_comp_forget₂_preservesFiniteLimits :
    PreservesFiniteLimits
      (fComponentFunctorFG (R := R) (S := S) ⋙
        forget₂ (FGModuleCat.{v} S) (ModuleCat.{v} S)) :=
  @preservesFiniteLimits_of_natIso _ _ _ _ _ _
    (fComponentFunctorFG_comp_forget₂Iso (R := R) (S := S)).symm
    forget₂_fComponent_preservesFiniteLimits

/-- Under noetherian hypotheses, `eComponentFunctorFG` preserves finite limits. -/
instance eComponentFunctorFG_preservesFiniteLimits :
    PreservesFiniteLimits
      (eComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _) :=
  @preservesFiniteLimits_of_reflects_of_preserves _ _ _ _ _ _
    eComponentFunctorFG
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))
    eComponentFG_comp_forget₂_preservesFiniteLimits
    inferInstance

/-- Under noetherian hypotheses, `fComponentFunctorFG` preserves finite limits. -/
instance fComponentFunctorFG_preservesFiniteLimits :
    PreservesFiniteLimits
      (fComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _) :=
  @preservesFiniteLimits_of_reflects_of_preserves _ _ _ _ _ _
    fComponentFunctorFG
    (forget₂ (FGModuleCat.{v} S) (ModuleCat.{v} S))
    fComponentFG_comp_forget₂_preservesFiniteLimits
    inferInstance

/-- Under noetherian hypotheses, `eComponentFunctorFG` is exact. -/
theorem eComponentFunctorFG_isExact :
    (eComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _).IsExact := by
  have : (eComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _).Additive :=
    inferInstance
  have : PreservesFiniteLimits
      (eComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _) := inferInstance
  have : PreservesFiniteColimits
      (eComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _) := inferInstance
  rw [Functor.isExact_iff_preservesFiniteLimits_and_colimits]
  exact ⟨inferInstance, inferInstance⟩

/-- Under noetherian hypotheses, `fComponentFunctorFG` is exact. -/
theorem fComponentFunctorFG_isExact :
    (fComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _).IsExact := by
  have : (fComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _).Additive :=
    inferInstance
  have : PreservesFiniteLimits
      (fComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _) := inferInstance
  have : PreservesFiniteColimits
      (fComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _) := inferInstance
  rw [Functor.isExact_iff_preservesFiniteLimits_and_colimits]
  exact ⟨inferInstance, inferInstance⟩

/-- `eComponentFunctorFG` is exact as a bundled instance. -/
instance eComponentFunctorFG_isExact_instance :
    (eComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _).IsExact :=
  eComponentFunctorFG_isExact

/-- `fComponentFunctorFG` is exact as a bundled instance. -/
instance fComponentFunctorFG_isExact_instance :
    (fComponentFunctorFG (R := R) (S := S) : FGModuleCat.{v} (R × S) ⥤ _).IsExact :=
  fComponentFunctorFG_isExact

end Noetherian

end ProdIdempotent
