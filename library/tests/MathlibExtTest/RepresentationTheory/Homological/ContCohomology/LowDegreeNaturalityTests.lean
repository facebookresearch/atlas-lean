/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.LowDegreeNaturality

/-!
# Tests for degree-zero continuous cohomology naturality

These clients pin the projection formula, identity/group/coefficient and
simultaneous naturality, the current shared-group-universe boundary, and the
fact that the implementation helpers stay private.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace MathlibExtTest.ContinuousCohomology.LowDegreeNaturalityTests

open TopRep ContRepresentation

universe u v w

variable {k : Type u} {G H : Type v}
variable [Ring k] [TopologicalSpace k]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {X : TopRep.{max v w, u, v} k G}
variable {Y : TopRep.{max v w, u, v} k H}

/-! ## Public formulas -/

example (X : TopRep.{max v w, u, v} k G) :
    ContinuousCohomology.π X 0 ≫
        (ContinuousCohomology.zeroIso X).hom =
      (ContinuousCohomology.cocycles₀Iso X).hom ≫
        (TopModuleCat.ofIso (ContinuousCohomology.d₀kerIso X)).hom :=
  ContinuousCohomology.π_comp_zeroIso_hom X

example (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y) :
    ContinuousCohomology.map φ f 0 ≫
        (ContinuousCohomology.zeroIso Y).hom =
      (ContinuousCohomology.zeroIso X).hom ≫
        TopRep.invariantsResMap (φ : H →* G) f :=
  ContinuousCohomology.zeroIso_naturality φ f

/-! ## Identity, group-only, coefficient-only, and simultaneous clients -/

example (X : TopRep.{max v w, u, v} k G) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) (𝟙 X) 0 ≫
        (ContinuousCohomology.zeroIso X).hom =
      (ContinuousCohomology.zeroIso X).hom ≫
        TopRep.invariantsResMap (MonoidHom.id G) (𝟙 X) :=
  ContinuousCohomology.zeroIso_naturality (ContinuousMonoidHom.id G) (𝟙 X)

example (φ : H →ₜ* G) (X : TopRep.{max v w, u, v} k G) :
    ContinuousCohomology.map φ
          (𝟙 (TopRep.res (φ : H →* G) X)) 0 ≫
        (ContinuousCohomology.zeroIso (TopRep.res (φ : H →* G) X)).hom =
      (ContinuousCohomology.zeroIso X).hom ≫
        TopRep.invariantsResMap (φ : H →* G)
          (𝟙 (TopRep.res (φ : H →* G) X)) :=
  ContinuousCohomology.zeroIso_naturality φ
    (𝟙 (TopRep.res (φ : H →* G) X))

example {X Y : TopRep.{max v w, u, v} k G} (f : X ⟶ Y) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) f 0 ≫
        (ContinuousCohomology.zeroIso Y).hom =
      (ContinuousCohomology.zeroIso X).hom ≫
        TopRep.invariantsResMap (MonoidHom.id G) f :=
  ContinuousCohomology.zeroIso_naturality (ContinuousMonoidHom.id G) f

/-! ## Ring and universe boundaries -/

section Noncommutative

variable [TopologicalSpace (Matrix (Fin 2) (Fin 2) ℤ)]

example (X : TopRep (Matrix (Fin 2) (Fin 2) ℤ) PUnit) :
    ContinuousCohomology.π X 0 ≫
        (ContinuousCohomology.zeroIso X).hom =
      (ContinuousCohomology.cocycles₀Iso X).hom ≫
        (TopModuleCat.ofIso (ContinuousCohomology.d₀kerIso X)).hom :=
  ContinuousCohomology.π_comp_zeroIso_hom X

/-- error: -/
#guard_msgs (error, substring := true) in
#synth CommRing (Matrix (Fin 2) (Fin 2) ℤ)

end Noncommutative

example (X : TopRep ℤ PUnit) :
    ContinuousCohomology.map (ContinuousMonoidHom.id PUnit) (𝟙 X) 0 ≫
        (ContinuousCohomology.zeroIso X).hom =
      (ContinuousCohomology.zeroIso X).hom ≫
        TopRep.invariantsResMap (MonoidHom.id PUnit) (𝟙 X) :=
  ContinuousCohomology.zeroIso_naturality
    (ContinuousMonoidHom.id PUnit) (𝟙 X)

example
    (X : TopRep.{2, 0, 1} ℤ (ULift.{1, 0} PUnit)) :
    ContinuousCohomology.π.{0, 1, 2} X 0 ≫
        (ContinuousCohomology.zeroIso.{0, 1, 2} X).hom =
      (ContinuousCohomology.cocycles₀Iso.{0, 1, 2} X).hom ≫
        (TopModuleCat.ofIso
          (ContinuousCohomology.d₀kerIso.{0, 1, 2} X)).hom :=
  ContinuousCohomology.π_comp_zeroIso_hom.{0, 1, 2} X

example
    (X : TopRep.{2, 0, 1} ℤ (ULift.{1, 0} PUnit)) :
    ContinuousCohomology.map.{0, 1, 2}
          (ContinuousMonoidHom.id (ULift.{1, 0} PUnit)) (𝟙 X) 0 ≫
        (ContinuousCohomology.zeroIso.{0, 1, 2} X).hom =
      (ContinuousCohomology.zeroIso.{0, 1, 2} X).hom ≫
        TopRep.invariantsResMap.{0, 1, 1, 2}
          (MonoidHom.id (ULift.{1, 0} PUnit)) (𝟙 X) :=
  ContinuousCohomology.zeroIso_naturality.{0, 1, 2}
    (ContinuousMonoidHom.id (ULift.{1, 0} PUnit)) (𝟙 X)

/-! ## Privacy and scope guards -/

/-- error: -/
#guard_msgs (error, substring := true) in
#check ContinuousCohomology.cocycles₀Iso_hom_iCycles

/-- error: -/
#guard_msgs (error, substring := true) in
#check ContinuousCohomology.cocycles₀Iso_hom_val

/-- error: -/
#guard_msgs (error, substring := true) in
#check ContinuousCohomology.cocycles₀Iso_naturality

/-- error: -/
#guard_msgs (error, substring := true) in
#check ContinuousCohomology.serreDimensionShift

/-- error: -/
#guard_msgs (error, substring := true) in
#check ContinuousCohomology.hochschildSerreEdge

#print axioms ContinuousCohomology.π_comp_zeroIso_hom
#print axioms ContinuousCohomology.zeroIso_naturality

end MathlibExtTest.ContinuousCohomology.LowDegreeNaturalityTests
