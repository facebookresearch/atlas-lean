/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DegreewiseWedgeKernelSequence

/-!
# Functorial degreewise wedge sequences and connecting maps

Every chain map induces the kernel, tensor-square and exterior-square
maps in the degreewise short exact sequence. The natural two-section
commutes with these maps. The connecting morphisms assemble into
a natural transformation killed by two, which vanishes when two is a
unit. The construction prolongs zero-preserving quadratic functors;
it requires no additive structure on the wedge-kernel functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uI

namespace exteriorPower

open CategoryTheory

variable (R : Type uR) [CommRing R]
  {I : Type uI} (c : ComplexShape I)

local notation "F₁" => twoTensorKernelFunctor.{uR, uM} R ⋙ ShortComplex.π₁
local notation "F₂" => twoTensorKernelFunctor.{uR, uM} R ⋙ ShortComplex.π₂
local notation "F₃" => twoTensorKernelFunctor.{uR, uM} R ⋙ ShortComplex.π₃

/-- A chain map induces the three component maps of the wedge-kernel sequence.

\(S(f):S(K)\to S(L),\quad(K(f),f\otimes f,\Lambda^2f)\).

Source: derived here. -/
def degreewiseWedgeKernelSequenceMap
    {K L : HomologicalComplex (ModuleCat.{uM} R) c} (f : K ⟶ L) :
    degreewiseWedgeKernelSequence R c K ⟶ degreewiseWedgeKernelSequence R c L where
  τ₁ := (Functor.mapHomologicalComplex F₁ c).map f
  τ₂ := (Functor.mapHomologicalComplex F₂ c).map f
  τ₃ := (Functor.mapHomologicalComplex F₃ c).map f
  comm₁₂ := (NatTrans.mapHomologicalComplex
    (Functor.whiskerLeft (twoTensorKernelFunctor R) ShortComplex.π₁Toπ₂) c).naturality f
  comm₂₃ := (NatTrans.mapHomologicalComplex
    (Functor.whiskerLeft (twoTensorKernelFunctor R) ShortComplex.π₂Toπ₃) c).naturality f

/-- Identity chain maps give identity sequence maps.

\(S(1_K)=1_{S(K)}\).

Source: derived here. -/
theorem degreewiseWedgeKernelSequenceMap_id
    (K : HomologicalComplex (ModuleCat.{uM} R) c) :
    degreewiseWedgeKernelSequenceMap R c (𝟙 K) = 𝟙 (degreewiseWedgeKernelSequence R c K) := by
  apply ShortComplex.hom_ext <;>
    simp only [degreewiseWedgeKernelSequenceMap, Functor.map_id, ShortComplex.id_τ₁,
      ShortComplex.id_τ₂, ShortComplex.id_τ₃]

/-- Sequence maps preserve the order of chain-map composition.

\(S(g\circ f)=S(g)\circ S(f)\).

Source: derived here. -/
theorem degreewiseWedgeKernelSequenceMap_comp
    {K L P : HomologicalComplex (ModuleCat.{uM} R) c} (f : K ⟶ L) (g : L ⟶ P) :
    degreewiseWedgeKernelSequenceMap R c (f ≫ g) =
      degreewiseWedgeKernelSequenceMap R c f ≫ degreewiseWedgeKernelSequenceMap R c g := by
  apply ShortComplex.hom_ext <;>
    simp only [degreewiseWedgeKernelSequenceMap, Functor.map_comp, ShortComplex.comp_τ₁,
      ShortComplex.comp_τ₂, ShortComplex.comp_τ₃]

/-- The degreewise wedge-kernel sequence is a functor on homological complexes.

\(S:\operatorname{Complex}(R,c)\to
\operatorname{ShortComplex}(\operatorname{Complex}(R,c))\).

Source: derived here. -/
def degreewiseWedgeKernelSequenceFunctor :
    HomologicalComplex (ModuleCat.{uM} R) c ⥤
      ShortComplex (HomologicalComplex (ModuleCat.{max uR uM} R) c) where
  obj K := degreewiseWedgeKernelSequence R c K
  map f := degreewiseWedgeKernelSequenceMap R c f
  map_id K := degreewiseWedgeKernelSequenceMap_id R c K
  map_comp f g := degreewiseWedgeKernelSequenceMap_comp R c f g

/-- The two-section commutes with every induced chain map of wedge sequences.

\(\chi_L\circ\Lambda^2(f)=T(f)\circ\chi_K\).

Source: derived here. -/
theorem degreewiseWedgeTwoSection_naturality
    {K L : HomologicalComplex (ModuleCat.{uM} R) c} (f : K ⟶ L) :
    (degreewiseWedgeKernelSequenceMap R c f).τ₃ ≫ degreewiseWedgeTwoSection R c L =
      degreewiseWedgeTwoSection R c K ≫ (degreewiseWedgeKernelSequenceMap R c f).τ₂ :=
  (NatTrans.mapHomologicalComplex (degreewiseWedgeTwoSectionNat R) c).naturality f

local notation "H₃" i =>
  (degreewiseWedgeKernelSequenceFunctor.{uR, uM} R c ⋙ ShortComplex.π₃) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{max uR uM} R) c i
local notation "H₁" j =>
  (degreewiseWedgeKernelSequenceFunctor.{uR, uM} R c ⋙ ShortComplex.π₁) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{max uR uM} R) c j

/-- The connecting maps are a natural transformation at every adjacent pair.

\(\partial_{i,j}:H_i(\Lambda^2(K))\to H_j(D(K))\).

Source: derived here. -/
def degreewiseWedgeBoundaryNat (i j : I) (hij : c.Rel i j) : H₃ i ⟶ H₁ j where
  app K := (degreewiseWedgeKernelSequence_shortExact R c K).δ i j hij
  naturality K L f := by
    change HomologicalComplex.homologyMap (degreewiseWedgeKernelSequenceMap R c f).τ₃ i ≫
        (degreewiseWedgeKernelSequence_shortExact R c L).δ i j hij =
      (degreewiseWedgeKernelSequence_shortExact R c K).δ i j hij ≫
        HomologicalComplex.homologyMap (degreewiseWedgeKernelSequenceMap R c f).τ₁ j
    exact (HomologicalComplex.HomologySequence.δ_naturality
      (degreewiseWedgeKernelSequenceMap R c f)
      (degreewiseWedgeKernelSequence_shortExact R c K)
      (degreewiseWedgeKernelSequence_shortExact R c L) i j hij).symm

/-- This natural transformation is killed by two as a whole family of connecting maps.

\(2\partial_{i,j}=0\).

Source: derived here. -/
theorem degreewiseWedgeBoundaryNat_two_eq_zero (i j : I) (hij : c.Rel i j) :
    (2 : ℕ) • degreewiseWedgeBoundaryNat R c i j hij = 0 := by
  apply NatTrans.ext
  funext K
  change (2 : ℕ) • (degreewiseWedgeKernelSequence_shortExact R c K).δ i j hij = 0
  exact degreewiseWedgeKernelSequence_boundary_two R c K i j hij

/-- A unit with value two makes the whole connecting natural transformation vanish.

\(u=2\in R^\times\Longrightarrow\partial_{i,j}=0\).

Source: derived here. -/
theorem degreewiseWedgeBoundaryNat_eq_zero_of_unit (u : Rˣ) (hu : (u : R) = 2)
    (i j : I) (hij : c.Rel i j) : degreewiseWedgeBoundaryNat R c i j hij = 0 := by
  apply NatTrans.ext
  funext K
  exact (degreewiseWedgeKernelSequence_shortExact R c K).δ_eq_zero_of_two_section_unit
    (degreewiseWedgeTwoSection R c K) (degreewiseWedgeTwoSection_comp R c K) u hu i j hij

end exteriorPower
