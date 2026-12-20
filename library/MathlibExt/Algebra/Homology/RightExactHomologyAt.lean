/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.RightExactHomologyNaturality
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Additive

/-!
# Right-exact homology at a zero outgoing differential

At a degree with zero outgoing differential, homology is the cokernel of the
incoming differential. A right-exact additive functor therefore has a native
homology comparison at that degree. The chart retains the actual homology
projection and is natural in maps between the eligible complexes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace HomologicalComplex

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {ι : Type*} {c : ComplexShape ι}
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
variable (K : HomologicalComplex C c) (i : ι)

/-- The native right-exact chart at a degree whose outgoing differential is zero. -/
def rightExactAtIso (hg : K.d i (c.next i) = 0) :
    F.obj (K.homology i) ≅ ((F.mapHomologicalComplex c).obj K).homology i :=
  ShortComplex.rightExactHomologyIso F (K.sc i) hg

/-- The comparison retains the actual homology inclusion into opcycles. -/
@[reassoc]
theorem rightExactAtIso_inclusion (hg : K.d i (c.next i) = 0) :
    (rightExactAtIso F K i hg).hom ≫
        ((F.mapHomologicalComplex c).obj K).homologyι i =
      F.map (K.homologyι i) ≫ (ShortComplex.rightExactOpcyclesIso F (K.sc i)).hom :=
  ShortComplex.rightExactHomologyIso_inclusion F (K.sc i) hg

/-- A cycle class is carried through the original cycle inclusion and mapped quotient. -/
@[reassoc]
theorem rightExactAtIso_projection (hg : K.d i (c.next i) = 0) :
    F.map (K.homologyπ i) ≫ (rightExactAtIso F K i hg).hom ≫
        ((F.mapHomologicalComplex c).obj K).homologyι i =
      F.map (K.iCycles i) ≫ ((F.mapHomologicalComplex c).obj K).pOpcycles i := by
  rw [rightExactAtIso_inclusion F K i hg, ← Category.assoc, ← F.map_comp,
    homology_π_ι, F.map_comp, Category.assoc]
  exact congrArg (fun z => F.map (K.iCycles i) ≫ z)
    (ShortComplex.rightExactOpcyclesIso_projection F (K.sc i))

variable {K} {L : HomologicalComplex C c}

/-- The native local chart commutes with every original complex map. -/
@[reassoc]
theorem rightExactAtIso_naturality (f : K ⟶ L)
    (hgK : K.d i (c.next i) = 0) (hgL : L.d i (c.next i) = 0) :
    F.map (homologyMap f i) ≫ (rightExactAtIso F L i hgL).hom =
      (rightExactAtIso F K i hgK).hom ≫
        homologyMap ((F.mapHomologicalComplex c).map f) i :=
  ShortComplex.rightExactHomologyIso_naturality F
    ((shortComplexFunctor C c i).map f) hgK hgL

/-- The inverse local comparison has its corresponding naturality characteristic. -/
@[reassoc]
theorem rightExactAtIso_inv_naturality (f : K ⟶ L)
    (hgK : K.d i (c.next i) = 0) (hgL : L.d i (c.next i) = 0) :
    homologyMap ((F.mapHomologicalComplex c).map f) i ≫
        (rightExactAtIso F L i hgL).inv =
      (rightExactAtIso F K i hgK).inv ≫ F.map (homologyMap f i) :=
  ShortComplex.rightExactHomologyIso_inv_naturality F
    ((shortComplexFunctor C c i).map f) hgK hgL

/-- The actual mapped homology map is obtained by conjugating the original map. -/
theorem rightExactAtIso_mapped_homologyMap (f : K ⟶ L)
    (hgK : K.d i (c.next i) = 0) (hgL : L.d i (c.next i) = 0) :
    homologyMap ((F.mapHomologicalComplex c).map f) i =
      (rightExactAtIso F K i hgK).inv ≫ F.map (homologyMap f i) ≫
        (rightExactAtIso F L i hgL).hom := by
  apply (cancel_epi (rightExactAtIso F K i hgK).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (rightExactAtIso_naturality F i f hgK hgL).symm

/-- A homology isomorphism at the eligible degree remains an isomorphism after coefficients. -/
theorem isIso_mapped_homologyMap_of_zero_outgoing (f : K ⟶ L)
    (hgK : K.d i (c.next i) = 0) (hgL : L.d i (c.next i) = 0)
    [IsIso (homologyMap f i)] :
    IsIso (homologyMap ((F.mapHomologicalComplex c).map f) i) := by
  rw [rightExactAtIso_mapped_homologyMap F i f hgK hgL]
  infer_instance

/-- A zero homology map at the eligible degree remains zero after coefficients. -/
theorem mapped_homologyMap_zero_of_zero_outgoing (f : K ⟶ L)
    (hgK : K.d i (c.next i) = 0) (hgL : L.d i (c.next i) = 0)
    (hf : homologyMap f i = 0) :
    homologyMap ((F.mapHomologicalComplex c).map f) i = 0 := by
  simp only [rightExactAtIso_mapped_homologyMap F i f hgK hgL, hf, F.map_zero,
    Limits.comp_zero, Limits.zero_comp]

end HomologicalComplex
