/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclicCoefficientProducts
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Exact coefficient sequences for an actual negative-cyclic diagram

A coefficient diagram consists of genuine graded mixed complexes and their
original maps. Its negative-cyclic diagram has fixed product terms and the
fixed d+uε differential. Additivity on the actual weight functors earns
additivity of the whole negative-cyclic functor. Exactness on the coefficient
cells then earns exactness of each nonsplit coefficient sequence after the
negative product totalization.

The uniform cell-exactness condition can come from flat ground tensor terms;
an actual coefficient splitting is a separate alternative. Neither arbitrary
torsion coefficients nor arbitrary bimodules are assumed to possess Connes B
or tensor exactness. The existing first-weight projection intertwines the
native connecting maps. No periodic or truncation-tower constructor is added.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

universe uR uA vA

namespace MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor

variable {R : Type uR} [CommRing R]
    {A : Type uA} [Category.{vA} A] [Abelian A]
    (F : A ⥤ GradedMixed R) (p : ℤ) (D : NegativeCyclicDiagram F p)
    [∀ w : ℤ, (F ⋙ weightFunctor w).Additive]

/-- The actual coefficient functor to a prescribed weight and cochain degree. -/
abbrev cellFunctor (w n : ℤ) : A ⥤ ModuleCat.{uR} R :=
  (F ⋙ weightFunctor w) ⋙ HomologicalComplex.eval (ModuleCat.{uR} R) (ComplexShape.up ℤ) n

/-- Additivity of the coefficient map holds on every literal closing product coordinate. -/
theorem termMap_source_add {X Y : A} (a b : X ⟶ Y) (n : ℤ) :
    termMap (F.map (a + b)) p n = termMap (F.map a) p n + termMap (F.map b) p n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  let w : ℤ := p + (i : ℤ)
  have h := congrArg (fun m : (F.obj X).weight w ⟶ (F.obj Y).weight w => m.f (n - 2 * (i : ℤ)))
    ((F ⋙ weightFunctor w).map_add (f := a) (g := b))
  exact ConcreteCategory.congr_hom h (x i)

/-- The normalized negative-cyclic functor is additive because its prescribed product maps are. -/
instance diagram_additive : D.complex.Additive where
  map_add {X Y a b} := by
    apply HomologicalComplex.hom_ext
    intro n
    apply (cancel_mono (D.termIso Y n).hom).1
    change (D.complex.map (a + b)).f n ≫ (D.termIso Y n).hom =
      ((D.complex.map a).f n + (D.complex.map b).f n) ≫ (D.termIso Y n).hom
    calc
      _ = (D.termIso X n).hom ≫ termMap (F.map (a + b)) p n := D.map_eq X Y (a + b) n
      _ = (D.termIso X n).hom ≫ (termMap (F.map a) p n + termMap (F.map b) p n) := by
        rw [termMap_source_add F p]
      _ = (D.termIso X n).hom ≫ termMap (F.map a) p n +
          (D.termIso X n).hom ≫ termMap (F.map b) p n :=
        Preadditive.comp_add _ _ _ (D.termIso X n).hom
          (termMap (F.map a) p n) (termMap (F.map b) p n)
      _ = (D.complex.map a).f n ≫ (D.termIso Y n).hom +
          (D.complex.map b).f n ≫ (D.termIso Y n).hom := by
        rw [D.map_eq X Y a n, D.map_eq X Y b n]
      _ = _ := (Preadditive.add_comp _ _ _ ((D.complex.map a).f n)
        ((D.complex.map b).f n) (D.termIso Y n).hom).symm

/-- The original coefficient short-complex zero relation is retained at every actual mixed weight. -/
theorem source_zero_weights (S : ShortComplex A) (w : ℤ) :
    (F.map S.f).map w ≫ (F.map S.g).map w = 0 := by
  change (F ⋙ weightFunctor w).map S.f ≫ (F ⋙ weightFunctor w).map S.g = 0
  rw [← Functor.map_comp, S.zero, Functor.map_zero]

/-- The degreewise actual negative sequence is the prescribed coefficient product sequence. -/
def sequenceDegreeIso (S : ShortComplex A) (n : ℤ) :
    (S.map D.complex).map (HomologicalComplex.eval (ModuleCat.{uR} R) (ComplexShape.up ℤ) n) ≅
      MathlibExt.Algebra.Homology.NegativeCyclicCoefficientProducts.termSequence
        (F.map S.f) (F.map S.g) (source_zero_weights F S) p n :=
  ShortComplex.isoMk (D.termIso S.X₁ n) (D.termIso S.X₂ n) (D.termIso S.X₃ n)
    (D.map_eq S.X₁ S.X₂ S.f n).symm (D.map_eq S.X₂ S.X₃ S.g n).symm

/-- Sequence-local short exactness on actual coefficient cells earns the full negative product SES. -/
theorem sequence_shortExact_of_cells (S : ShortComplex A)
    (hcells : ∀ w n, (S.map (cellFunctor F w n)).ShortExact) :
    (S.map D.complex).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  have h : ∀ w a,
      (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientProducts.cellSequence
        (F.map S.f) (F.map S.g) (source_zero_weights F S) w a).ShortExact := by
    intro w a
    change (S.map (cellFunctor F w a)).ShortExact
    exact hcells w a
  exact ShortComplex.shortExact_of_iso (sequenceDegreeIso F p D S n).symm
    (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientProducts.termSequence_shortExact
      (F.map S.f) (F.map S.g) (source_zero_weights F S) h p n)

/-- Uniformly exact coefficient cell functors transport any actual short exact coefficient sequence. -/
theorem sequence_shortExact_of_exact_cells
    [∀ w n, PreservesFiniteLimits (cellFunctor F w n)]
    [∀ w n, PreservesFiniteColimits (cellFunctor F w n)]
    (S : ShortComplex A) (hS : S.ShortExact) : (S.map D.complex).ShortExact :=
  sequence_shortExact_of_cells F p D S (fun w n => hS.map_of_exact (cellFunctor F w n))

/-- An earned coefficient splitting is an alternative to flat/exact ground tensor terms. -/
theorem sequence_shortExact_of_splitting (S : ShortComplex A) (s : S.Splitting) :
    (S.map D.complex).ShortExact :=
  sequence_shortExact_of_cells F p D S
    (fun w n => (s.map (cellFunctor F w n)).shortExact)

/-- Exact product cells earn exactness of the actual normalized negative-cyclic coefficient functor. -/
theorem diagram_exact_of_exact_cells
    [∀ w n, PreservesFiniteLimits (cellFunctor F w n)]
    [∀ w n, PreservesFiniteColimits (cellFunctor F w n)] :
    exactFunctor A (CochainComplex (ModuleCat.{uR} R) ℤ) D.complex := by
  apply (exactFunctor_iff _).2
  exact ((Functor.exact_tfae D.complex).out 1 4).mp
    (fun S hS => sequence_shortExact_of_exact_cells F p D S hS)

/-- The actual coefficient sequence in negative products has its native cohomological connecting map. -/
def connecting (S : ShortComplex A)
    (hcells : ∀ w n, (S.map (cellFunctor F w n)).ShortExact) (n : ℤ) :
    (D.complex.obj S.X₃).homology n ⟶ (D.complex.obj S.X₁).homology (n + 1) :=
  (sequence_shortExact_of_cells F p D S hcells).δ n (n + 1) (by rfl)

/-- The original quotient homology map is killed by the earned negative connecting homomorphism. -/
@[reassoc]
theorem quotient_comp_connecting (S : ShortComplex A)
    (hcells : ∀ w n, (S.map (cellFunctor F w n)).ShortExact) (n : ℤ) :
    homologyMap (D.complex.map S.g) n ≫ connecting F p D S hcells n = 0 :=
  (sequence_shortExact_of_cells F p D S hcells).comp_δ n (n + 1) (by rfl)

/-- The negative connecting homomorphism is killed by the original next-degree injection. -/
@[reassoc]
theorem connecting_comp_injection (S : ShortComplex A)
    (hcells : ∀ w n, (S.map (cellFunctor F w n)).ShortExact) (n : ℤ) :
    connecting F p D S hcells n ≫ homologyMap (D.complex.map S.f) (n + 1) = 0 :=
  (sequence_shortExact_of_cells F p D S hcells).δ_comp n (n + 1) (by rfl)

/-- The middle native cohomology window is exact for the actual negative coefficient sequence. -/
theorem homology_middle_exact (S : ShortComplex A)
    (hcells : ∀ w n, (S.map (cellFunctor F w n)).ShortExact) (n : ℤ) :
    ((S.map D.complex).map (homologyFunctor (ModuleCat.{uR} R) (ComplexShape.up ℤ) n)).Exact :=
  (sequence_shortExact_of_cells F p D S hcells).homology_exact₂ n

/-- Exactness at right coefficient homology uses the actual quotient and connecting maps. -/
theorem homology_quotient_connecting_exact (S : ShortComplex A)
    (hcells : ∀ w n, (S.map (cellFunctor F w n)).ShortExact) (n : ℤ) :
    (ShortComplex.mk (homologyMap (D.complex.map S.g) n)
      (connecting F p D S hcells n) (quotient_comp_connecting F p D S hcells n)).Exact :=
  (sequence_shortExact_of_cells F p D S hcells).homology_exact₃ n (n + 1) (by rfl)

/-- Exactness at the next left coefficient homology uses the same native connecting map. -/
theorem homology_connecting_injection_exact (S : ShortComplex A)
    (hcells : ∀ w n, (S.map (cellFunctor F w n)).ShortExact) (n : ℤ) :
    (ShortComplex.mk (connecting F p D S hcells n)
      (homologyMap (D.complex.map S.f) (n + 1))
      (connecting_comp_injection F p D S hcells n)).Exact :=
  (sequence_shortExact_of_cells F p D S hcells).homology_exact₁ n (n + 1) (by rfl)

/-- An actual map of coefficient short complexes gives connecting naturality in the negative total. -/
@[reassoc]
theorem connecting_naturality {S T : ShortComplex A}
    (hS : ∀ w n, (S.map (cellFunctor F w n)).ShortExact)
    (hT : ∀ w n, (T.map (cellFunctor F w n)).ShortExact) (φ : S ⟶ T) (n : ℤ) :
    connecting F p D S hS n ≫ homologyMap (D.complex.map φ.τ₁) (n + 1) =
      homologyMap (D.complex.map φ.τ₃) n ≫ connecting F p D T hT n :=
  HomologicalComplex.HomologySequence.δ_naturality (D.complex.mapShortComplex.map φ)
    (sequence_shortExact_of_cells F p D S hS) (sequence_shortExact_of_cells F p D T hT)
    n (n + 1) (by rfl)

/-- The first-weight sequence is short exact by its actual coefficient cells, without a product argument. -/
theorem firstWeight_sequence_shortExact (S : ShortComplex A)
    (hcells : ∀ w n, (S.map (cellFunctor F w n)).ShortExact) :
    (S.map (F ⋙ weightFunctor p)).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  exact hcells p n

/-- The existing i=0 projection gives an actual map from the negative product SES to its first weight. -/
def firstWeightSequenceMap (S : ShortComplex A) :
    S.map D.complex ⟶ S.map (F ⋙ weightFunctor p) :=
  S.mapNatTrans D.projection

/-- The actual first-coefficient projection intertwines the native connecting maps. -/
theorem connecting_firstWeight (S : ShortComplex A)
    (hcells : ∀ w n, (S.map (cellFunctor F w n)).ShortExact) (n : ℤ) :
    connecting F p D S hcells n ≫
        homologyMap (firstWeightSequenceMap F p D S).τ₁ (n + 1) =
      homologyMap (firstWeightSequenceMap F p D S).τ₃ n ≫
        (firstWeight_sequence_shortExact F p S hcells).δ n (n + 1) (by rfl) :=
  HomologicalComplex.HomologySequence.δ_naturality (firstWeightSequenceMap F p D S)
    (sequence_shortExact_of_cells F p D S hcells)
    (firstWeight_sequence_shortExact F p S hcells) n (n + 1) (by rfl)

/-- Original coefficient-sequence maps commute with the same fixed first-weight projection. -/
theorem firstWeightSequenceMap_naturality {S T : ShortComplex A} (φ : S ⟶ T) :
    D.complex.mapShortComplex.map φ ≫ firstWeightSequenceMap F p D T =
      firstWeightSequenceMap F p D S ≫ (F ⋙ weightFunctor p).mapShortComplex.map φ := by
  apply ShortComplex.hom_ext
  · exact D.projection.naturality φ.τ₁
  · exact D.projection.naturality φ.τ₂
  · exact D.projection.naturality φ.τ₃

end MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor
