/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBoundaryCoefficient
import MathlibExt.AlgebraicTopology.SingularHomology.HomologyCoproducts
import MathlibExt.CategoryTheory.Preadditive.SignedDiagonal
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# Relative homology of a cylinder and the signed track of a homotopy

Order the two ends by time zero followed by time one. We choose the suspension coordinate whose
boundary on the end space is the first inclusion minus the second. A map of the cylinder pair
into another pair sends a class in this coordinate to one whose boundary is the corresponding
difference of endpoint maps. This includes homotopies in an ambient space with both ends in
a subspace; the intervening maps need not take values in that subspace.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  Example 2.48, p. 151. Page numbers here are those of that edition.
-/

universe u

open CategoryTheory Limits HomologicalComplex Topology Set unitInterval

noncomputable section

namespace AlgebraicTopology.CylinderEnds

private abbrev cyl (X : TopCat.{u}) := TopCat.of (I × X)
private abbrev ends (X : TopCat.{u}) := TopCat.of (X ⊕ X)

private def sectionAt (X : TopCat.{u}) (t : I) : X ⟶ cyl X :=
  TopCat.ofHom ⟨fun x ↦ (t, x), by fun_prop⟩

private def forgetTime (X : TopCat.{u}) : cyl X ⟶ X := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
private abbrev left (X : TopCat.{u}) : X ⟶ ends X := (TopCat.binaryCofan X X).inl
private abbrev right (X : TopCat.{u}) : X ⟶ ends X := (TopCat.binaryCofan X X).inr

private def both (X : TopCat.{u}) : ends X ⟶ cyl X := TopCat.ofHom
  ⟨Sum.elim (sectionAt X 0) (sectionAt X 1),
    (sectionAt X 0).hom.continuous.sumElim (sectionAt X 1).hom.continuous⟩

private lemma both_embedding (X : TopCat.{u}) : IsEmbedding (both X) := by
  have he (t : I) : IsClosedEmbedding (fun x : X ↦ (t, x)) :=
    .of_continuous_injective_isClosedMap (by fun_prop) (isEmbedding_prodMkRight t).injective
      (isClosedMap_prodMk_left t)
  apply ((he 0).sumElim (he 1) ?_).isEmbedding
  exact Sum.elim_injective.mpr ⟨(he _).injective, (he _).injective,
    fun _ _ h ↦ zero_ne_one (congrArg Prod.fst h)⟩

/-- **The cylinder pair with its two ordered ends.**
The ambient space is $I\times X$. Its end subspace is the disjoint union of two copies of $X$,
included at times zero and one, respectively. A map of spaces acts on the $X$ coordinate.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the cylinder relative to its two ends. -/
@[expose] public def cylinder : TopCat.{u} ⥤ TopPair.{u} where
  obj X := TopPair.of (X := TopCat.of (I × X)) (A := TopCat.of (X ⊕ X))
    (TopCat.ofHom ⟨Sum.elim (fun x ↦ (0, x)) (fun x ↦ (1, x)), by fun_prop⟩)
    (by exact both_embedding X)
  map f := TopPair.ofHom (TopCat.ofHom ⟨Prod.map id f, continuous_id.prodMap f.hom.continuous⟩)
    (TopCat.ofHom ⟨Sum.map f f, f.hom.continuous.sumMap f.hom.continuous⟩)
    (by ext (x | x) <;> rfl)
  map_id _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext (x | x) <;> rfl
    · rfl
  map_comp _ _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext (x | x) <;> rfl
    · rfl

private def retraction (X : TopCat.{u}) :
    TopCat.Homotopy (forgetTime X ≫ sectionAt X 0) (𝟙 (cyl X)) where
  toFun z := (z.1 * z.2.1, z.2.2)
  continuous_toFun := by fun_prop
  map_zero_left x := by change ((0 : I) * x.1, x.2) = (0, x.2); simp
  map_one_left x := by change ((1 : I) * x.1, x.2) = x; simp

private abbrev H (R : AddCommGrpCat.{u}) (n : ℕ) :=
  (singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj R
private abbrev Rel := relativeSingularHomologyFunctor.{u} AddCommGrpCat.{u}

variable (R : AddCommGrpCat.{u}) (n : ℕ) (X : TopCat.{u})

private lemma retract_eq : (H R n).map (forgetTime X) ≫ (H R n).map (sectionAt X 0) = 𝟙 _ := by
  rw [← Functor.map_comp, ← (H R n).map_id]
  exact (retraction X).congr_homologyMap_singularChainComplexFunctor R n

private abbrev A := (H R n).obj X
private abbrev firstMap := (H R n).map (left X)
private abbrev lastMap := (H R n).map (right X)
private abbrev incl := (H R n).map (both X)
private abbrev foldMap := incl R n X ≫ (H R n).map (forgetTime X)
private abbrev boundary : (Rel R (n + 1)).obj (cylinder.obj X) ⟶ (H R n).obj (ends X) :=
  (relativeSingularBoundary AddCommGrpCat.{u} R n).app (cylinder.obj X)
private abbrev anti := firstMap R n X - lastMap R n X

private def endsColimit : IsColimit (BinaryCofan.mk (firstMap R n X) (lastMap R n X)) := by
  have : PreservesColimitsOfShape (Discrete WalkingPair) (H R n) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence (Equiv.ulift.{u} (α := WalkingPair))) _
  exact mapIsColimitOfPreservesOfIsColimit (H R n) _ _ (TopCat.binaryCofanIsColimit X X)

private def endsIso : A R n X ⊞ A R n X ≅ (H R n).obj (ends X) :=
  (BinaryBiproduct.isColimit _ _).coconePointUniqueUpToIso (endsColimit R n X)

private lemma bipL : biprod.inl ≫ (endsIso R n X).hom = firstMap R n X :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (BinaryBiproduct.isColimit _ _) (endsColimit R n X)
    ⟨WalkingPair.left⟩

private lemma bipR : biprod.inr ≫ (endsIso R n X).hom = lastMap R n X :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (BinaryBiproduct.isColimit _ _) (endsColimit R n X)
    ⟨WalkingPair.right⟩

private def spaceIso : A R n X ≅ (H R n).obj (cyl X) where
  hom := (H R n).map (sectionAt X 0)
  inv := (H R n).map (forgetTime X)
  hom_inv_id := by
    rw [← Functor.map_comp, show sectionAt X 0 ≫ forgetTime X = 𝟙 X from rfl, (H R n).map_id]
  inv_hom_id := retract_eq R n X

-- Both endpoint inclusions are the identity after projection; their coproduct is the fold.
private lemma fold_square :
    biprodFold (A R n X) ≫ (spaceIso R n X).hom = (endsIso R n X).hom ≫ incl R n X := by
  apply (cancel_mono (spaceIso R n X).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc]
  change biprodFold _ = (endsIso R n X).hom ≫ foldMap R n X
  apply biprod.hom_ext' <;> rw [← Category.assoc]
  · rw [bipL, biprod_inl_comp_fold]
    unfold firstMap foldMap incl
    rw [← Functor.map_comp, ← Functor.map_comp,
      show left X ≫ both X ≫ forgetTime X = 𝟙 X from rfl, (H R n).map_id]
  · rw [bipR, biprod_inr_comp_fold]
    unfold lastMap foldMap incl
    rw [← Functor.map_comp, ← Functor.map_comp,
      show right X ≫ both X ≫ forgetTime X = 𝟙 X from rfl, (H R n).map_id]

private lemma incl_epi : Epi (incl R n X) := by
  have h : ((H R n).map (forgetTime X) ≫ firstMap R n X) ≫ incl R n X = 𝟙 _ := by
    rw [Category.assoc]
    unfold firstMap incl
    rw [← Functor.map_comp, show left X ≫ both X = sectionAt X 0 from rfl, retract_eq]
  exact epi_of_epi_fac h

private abbrev chains :=
  (singularPairShortComplexFunctor.{u} AddCommGrpCat.{u} R).obj (cylinder.obj X)
private abbrev toRelative : (H R n).obj (cyl X) ⟶ (Rel R n).obj (cylinder.obj X) :=
  singularHomologyPairQuotientMap AddCommGrpCat.{u} R (cylinder.obj X) n

private lemma toRelative_zero : toRelative R n X = 0 := by
  have := incl_epi R n X
  apply (cancel_epi (incl R n X)).mp
  rw [comp_zero]
  exact singularHomologyMap_snd_comp_singularHomologyPairQuotientMap _ R (cylinder.obj X) n

private lemma mono_boundary : Mono (boundary R n X) :=
  ((singularPairShortComplex_shortExact _ R (cylinder.obj X)).homology_exact₃ (n + 1) n rfl).mono_g
    (toRelative_zero R (n + 1) X)

private abbrev relKernel : KernelFork (incl R n X) := KernelFork.ofι (boundary R n X)
  ((singularPairShortComplex_shortExact _ R (cylinder.obj X)).δ_comp (n + 1) n rfl)

private def relLim : IsLimit (relKernel R n X) := by
  have := mono_boundary R n X
  let S := ShortComplex.mk (boundary R n X) (incl R n X)
    ((singularPairShortComplex_shortExact _ R (cylinder.obj X)).δ_comp (n + 1) n rfl)
  have he : S.Exact :=
    (singularPairShortComplex_shortExact _ R (cylinder.obj X)).homology_exact₁ (n + 1) n rfl
  exact he.fIsKernel

private def coordIso : A R n X ≅ (Rel R (n + 1)).obj (cylinder.obj X) :=
  biprodSignedDiagonalKernelIso _ ≪≫
    kernel.mapIso _ (incl R n X) (endsIso R n X) (spaceIso R n X) (fold_square R n X) ≪≫
    (kernelIsKernel _).conePointUniqueUpToIso (relLim R n X)

private lemma iso_boundary : (coordIso R n X).hom ≫ boundary R n X = anti R n X := by
  let u := biprodSignedDiagonalKernelIso (A R n X)
  let v := kernel.mapIso _ (incl R n X) (endsIso R n X) (spaceIso R n X) (fold_square R n X)
  let w : kernel (incl R n X) ≅ (Rel R (n + 1)).obj (cylinder.obj X) :=
    (kernelIsKernel _).conePointUniqueUpToIso (relLim R n X)
  have hw : w.hom ≫ boundary R n X = kernel.ι (incl R n X) :=
    IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel _) (relLim R n X)
      WalkingParallelPair.zero
  have hv : v.hom ≫ kernel.ι (incl R n X) = kernel.ι (biprodFold (A R n X)) ≫ (endsIso R n X).hom :=
    kernel.lift_ι _ _ _
  change (u.hom ≫ v.hom ≫ w.hom) ≫ boundary R n X = _
  rw [Category.assoc, Category.assoc, hw, hv, ← Category.assoc]
  change ((biprodSignedDiagonalKernelIso (A R n X)).hom ≫ _) ≫ _ = _
  rw [biprodSignedDiagonalKernelIso_hom_ι, biprodSignedDiagonal, biprod.lift_eq,
    Preadditive.neg_comp, Category.id_comp, Category.id_comp, Preadditive.add_comp,
    Preadditive.neg_comp, bipL, bipR, anti, sub_eq_add_neg]

private lemma signedImage {P : TopPair.{u}} (f : cylinder.obj X ⟶ P) :
    (coordIso R n X).hom ≫ (Rel R (n + 1)).map f ≫ (relativeSingularBoundary _ R n).app P =
      (H R n).map (left X ≫ TopPair.Hom.snd f) - (H R n).map (right X ≫ TopPair.Hom.snd f) := by
  let g : ends X ⟶ P.snd := TopPair.Hom.snd f
  have h : (Rel R (n + 1)).map f ≫ (relativeSingularBoundary _ R n).app P =
      boundary R n X ≫ (H R n).map g := (relativeSingularBoundary _ R n).naturality f
  rw [h]
  change (coordIso R n X).hom ≫ boundary R n X ≫ (H R n).map g =
    (H R n).map (left X ≫ g) - (H R n).map (right X ≫ g)
  rw [← Category.assoc, iso_boundary, anti, Preadditive.sub_comp]
  exact congrArg₂ (· - ·) ((H R n).map_comp (left X) g).symm ((H R n).map_comp (right X) g).symm

omit X in
private lemma natural {Y Z : TopCat.{u}} (f : Y ⟶ Z) :
    (H R n).map f ≫ (coordIso R n Z).hom =
      (coordIso R n Y).hom ≫ (Rel R (n + 1)).map (cylinder.map f) := by
  have := mono_boundary R n Z
  apply (cancel_mono (boundary R n Z)).mp
  rw [Category.assoc, iso_boundary, Category.assoc]
  change _ = (coordIso R n Y).hom ≫ (Rel R (n + 1)).map (cylinder.map f) ≫
    (relativeSingularBoundary _ R n).app _
  rw [signedImage, anti, Preadditive.comp_sub, firstMap, lastMap,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- **The signed suspension coordinate for a cylinder relative to its ends.**
For any abelian coefficient group $G$ and degree $n\ge 0$, there is an isomorphism from
$H_n(X;G)$ to $H_{n+1}(I\times X,\{0,1\}\times X;G)$, natural in $X$. Its sign convention
puts the positive copy of a class at time zero and the negative copy at time one.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the integral cylinder identification and
ordered signs. The arbitrary abelian coefficient form and functorial packaging are derived here. -/
public def suspensionIso :
    (singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj R ≅
      cylinder ⋙ relativeSingularHomologyFunctor.{u} AddCommGrpCat.{u} R (n + 1) :=
  NatIso.ofComponents (coordIso R n) (fun f ↦ natural R n f)

/-- **The boundary after mapping a cylinder pair is the difference of the endpoint maps.**
Under the signed cylinder isomorphism, a map of pairs to $(Y,A)$ with restrictions
$a,b:X\to A$ on the two ends takes a class $z$ to a relative class of boundary $a_*z-b_*z$.
For the identity map of the cylinder pair this describes the boundary itself as $(z,-z)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the signed boundary in the cylinder and its
image under the two attaching maps. The statement here allows any map of pairs and coefficients. -/
public theorem suspension_boundary_map {P : TopPair.{u}} (f : cylinder.obj X ⟶ P) :
    (suspensionIso R n).hom.app X ≫
      (relativeSingularHomologyFunctor.{u} AddCommGrpCat.{u} R (n + 1)).map f ≫
        (relativeSingularBoundary _ R n).app P =
      ((singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj R).map
          ((TopCat.binaryCofan X X).inl ≫ TopPair.Hom.snd f) -
        ((singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj R).map
          ((TopCat.binaryCofan X X).inr ≫ TopPair.Hom.snd f) :=
  signedImage R n X f

/-- **Changing coefficients commutes with the relative cylinder isomorphism.**
For a homomorphism $G\to G'$ of abelian groups, changing coefficients before or after the
signed suspension gives the same class in the relative homology of the cylinder.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the integral coordinate. Its naturality
under arbitrary coefficient homomorphisms is derived here. -/
public theorem suspension_naturality_coefficient {S : AddCommGrpCat.{u}} (a : R ⟶ S) :
    ((singularHomologyFunctor.{u} AddCommGrpCat.{u} n).map a).app X ≫
      (suspensionIso S n).hom.app X =
      (suspensionIso R n).hom.app X ≫
        ((relativeSingularHomologyCoefficientFunctor (C := AddCommGrpCat.{u}) (n + 1)).map a).app
          (cylinder.obj X) := by
  have := mono_boundary S n X
  let ρ : (Rel R (n + 1)).obj (cylinder.obj X) ⟶ (Rel S (n + 1)).obj (cylinder.obj X) :=
    ((relativeSingularHomologyCoefficientFunctor (C := AddCommGrpCat.{u}) (n + 1)).map a).app _
  let α := (singularHomologyFunctor.{u} AddCommGrpCat.{u} n).map a
  have square : ρ ≫ boundary S n X = boundary R n X ≫ α.app (ends X) :=
    relativeSingularBoundary_naturality_coefficient _ _ _ _
  apply (cancel_mono (boundary S n X)).mp
  change (α.app X ≫ (coordIso S n X).hom) ≫ boundary S n X =
    ((coordIso R n X).hom ≫ ρ) ≫ boundary S n X
  rw [Category.assoc, iso_boundary, Category.assoc, square, ← Category.assoc, iso_boundary]
  change α.app X ≫ (firstMap S n X - lastMap S n X) =
    (firstMap R n X - lastMap R n X) ≫ α.app (ends X)
  rw [Preadditive.comp_sub, Preadditive.sub_comp]
  exact congrArg₂ (· - ·) (α.naturality (left X)).symm (α.naturality (right X)).symm

/-- **The relative zeroth homology of a cylinder with both ends is zero.**
The relative group $H_0(I\times X,\{0,1\}\times X;G)$ vanishes
for every abelian coefficient group $G$, also when $X$ is empty or disconnected.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for surjectivity from the ends in the integral
pair sequence. The degree-zero statement with arbitrary coefficients is derived here. -/
public theorem isZero_relative_zero :
    IsZero ((relativeSingularHomologyFunctor.{u} AddCommGrpCat.{u} R 0).obj (cylinder.obj X)) := by
  have := (singularPairShortComplex_shortExact _ R (cylinder.obj X)).epi_g
  have : Epi (toRelative R 0 X) := epi_homologyMap_of_epi_of_not_rel (chains R X).g 0
    (by intro j; change j + 1 ≠ 0; omega)
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (toRelative R 0 X)).mp
  rw [toRelative_zero, zero_comp, zero_comp]

private def homotopyPair {P : TopPair.{u}} (a b : X ⟶ P.snd)
    (F : TopCat.Homotopy (a ≫ P.map) (b ≫ P.map)) : cylinder.obj X ⟶ P :=
  TopPair.ofHom (TopCat.ofHom F.toContinuousMap)
    (TopCat.ofHom ⟨Sum.elim a b, a.hom.continuous.sumElim b.hom.continuous⟩) (by
      ext (x | x)
      · exact (F.map_zero_left x).symm
      · exact (F.map_one_left x).symm)

/-- **Relative homology track of an ambient homotopy.**
A homotopy in $Y$ between maps $a,b:X\to A\subseteq Y$ gives a homomorphism
$H_n(X;G)\to H_{n+1}(Y,A;G)$: take the signed cylinder class and map the cylinder into
the pair by the given homotopy. Only the endpoint maps are required to lie in $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the attaching cylinder map in relative
homology. The track for an arbitrary ambient homotopy is derived here. -/
public def track {P : TopPair.{u}} (a b : X ⟶ P.snd) (F : TopCat.Homotopy (a ≫ P.map) (b ≫ P.map)) :
    ((singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj R).obj X ⟶
      (relativeSingularHomologyFunctor.{u} AddCommGrpCat.{u} R (n + 1)).obj P :=
  (coordIso R n X).hom ≫ (Rel R (n + 1)).map (homotopyPair X a b F)

/-- **Boundary of a relative homology track.**
With the time-zero-positive convention, the boundary of the track of $z$ is the image of
$z$ under the initial map minus its image under the final map, in the homology of the subspace.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the endpoint difference in the attached
cylinder. Its arbitrary-homotopy form is derived here. -/
public theorem track_boundary {P : TopPair.{u}} (a b : X ⟶ P.snd)
    (F : TopCat.Homotopy (a ≫ P.map) (b ≫ P.map)) :
    track R n X a b F ≫ (relativeSingularBoundary _ R n).app P =
      ((singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj R).map a -
        ((singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj R).map b := by
  change (_ ≫ _) ≫ _ = _
  rw [Category.assoc, signedImage]
  rfl

private def reversePair : cylinder.obj X ⟶ cylinder.obj X :=
  TopPair.ofHom (TopCat.ofHom ⟨fun z ↦ (unitInterval.symm z.1, z.2), by fun_prop⟩)
    (TopCat.ofHom ⟨Sum.swap, continuous_sum_swap⟩) (by
      ext (y | y)
      · change ((1 : I), y) = (unitInterval.symm 0, y); simp
      · change ((0 : I), y) = (unitInterval.symm 1, y); simp)

private lemma reverse_sign : (Rel R (n + 1)).map (reversePair X) = -𝟙 _ := by
  apply (cancel_epi (coordIso R n X).hom).mp
  have := mono_boundary R n X
  apply (cancel_mono (boundary R n X)).mp
  rw [Category.assoc, Preadditive.comp_neg, Category.comp_id, Preadditive.neg_comp, iso_boundary]
  have hs := signedImage R n X (reversePair X)
  change (coordIso R n X).hom ≫ (Rel R (n + 1)).map (reversePair X) ≫ boundary R n X =
    lastMap R n X - firstMap R n X at hs
  rw [hs, anti, neg_sub]

/-- **Reversing a homotopy negates its relative track.**
If the homotopy is traversed from its final map back to its initial map, its track is the
negative of the original homomorphism into relative homology, not just a class with opposite
boundary.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the signed cylinder coordinate. The time
reversal identity for arbitrary tracks is derived here. -/
public theorem track_symm {P : TopPair.{u}} (a b : X ⟶ P.snd)
    (F : TopCat.Homotopy (a ≫ P.map) (b ≫ P.map)) :
    track R n X b a F.symm = -track R n X a b F := by
  have h : homotopyPair X b a F.symm = reversePair X ≫ homotopyPair X a b F := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext (x | x) <;> rfl
    · rfl
  rw [track, h, Functor.map_comp, reverse_sign, Preadditive.neg_comp, Category.id_comp,
    Preadditive.comp_neg]
  rfl

end AlgebraicTopology.CylinderEnds

end
