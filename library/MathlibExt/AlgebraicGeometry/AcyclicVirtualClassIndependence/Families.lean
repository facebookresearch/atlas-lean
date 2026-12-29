/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AcyclicVirtualClassIndependence.PolynomialPrimes

/-!
# Polynomial cylinders of flat families

Pull the closed immersion of the total space back along the product of a
cylinder with the identity of the parameter line. Pasting pullback squares
identifies the scheme-theoretic fibre inclusions at every complex parameter.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry.GeometricChow

namespace MathlibExt.AlgebraicGeometry.POTCylinder

variable {X Z : ComplexScheme} (p : Z ⟶ X) {c d : ℕ}

private def productMap : pullback Z.hom affineLine.hom ⟶ pullback X.hom affineLine.hom :=
  pullback.lift (pullback.fst _ _ ≫ p.left) (pullback.snd _ _)
    (by rw [Category.assoc, Over.w, pullback.condition])

private theorem productSquare : IsPullback (productMap p) (pullback.fst Z.hom affineLine.hom)
    (pullback.fst X.hom affineLine.hom) p.left := by
  refine IsPullback.of_right (h₁₂ := pullback.snd X.hom affineLine.hom)
    (h₂₂ := X.hom) ?_ (by simp [productMap])
    (IsPullback.of_hasPullback X.hom affineLine.hom).flip
  rw [productMap, pullback.lift_snd, Over.w]
  exact (IsPullback.of_hasPullback Z.hom affineLine.hom).flip

private theorem parameter_natural (a : ℂ) :
    parameterSection Z a ≫ productMap p = p.left ≫ parameterSection X a := by
  apply pullback.hom_ext <;> simp [productMap, parameterSection]

private theorem fibre_square {U V S T : Scheme.{0}} {u : V ⟶ U} {i : S ⟶ U} {j : T ⟶ V}
    {q : T ⟶ S} (sq : IsPullback q j i u) (s : X.left ⟶ U) (t : Z.left ⟶ V)
    (comm : t ≫ u = p.left ≫ s) :
    ∃ k : pullback j t ⟶ pullback i s,
      IsPullback k (pullback.snd j t) (pullback.snd i s) p.left := by
  have outer := (IsPullback.of_hasPullback j t).paste_horiz sq
  rw [comm] at outer
  let k := pullback.lift (pullback.fst j t ≫ q) (pullback.snd j t ≫ p.left)
    (show _ ≫ i = _ ≫ s by simpa only [Category.assoc] using outer.w)
  refine ⟨k, ?_⟩
  apply IsPullback.of_right (h₁₂ := pullback.fst i s) (h₂₂ := s) _
    (by simp [k]) (IsPullback.of_hasPullback i s)
  rw [show k ≫ pullback.fst i s = pullback.fst j t ≫ q from pullback.lift_fst _ _ _]
  exact outer

private theorem noetherian {U V : Scheme.{0}} [IsNoetherian V] (f : U ⟶ V)
    [LocallyOfFiniteType f] [QuasiCompact f] : IsNoetherian U := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  exact ⟨⟩

/-- For a cylinder of rank `c` between complex schemes with affine target and
Noetherian source, every flat family in dimension `d` on the target lifts to a
flat family in dimension `d + c` on the source, with each fibre inclusion obtained
by base change along the given cylinder projection. -/
public theorem transport [IsAffine X.left] [IsNoetherian Z.left] (hp : Cylinder c p.left)
    (F : FlatFamily X d) : ∃ G : FlatFamily Z (d + c), ∀ a : ℂ,
      ∃ k : G.fibre a ⟶ F.fibre a,
        IsPullback k (G.fibreInclusion a) (F.fibreInclusion a) p.left := by
  let u := productMap p
  let T := pullback F.inclusion u
  let j := pullback.snd F.inclusion u
  let q := pullback.fst F.inclusion u
  have sq : IsPullback q j F.inclusion u := IsPullback.of_hasPullback _ _
  have hu : Cylinder c u := hp.baseChange (productSquare p).flip
  have hq : Cylinder c q := hu.baseChange sq.flip
  have : IsAffine affineLine.left := by unfold affineLine; dsimp; infer_instance
  have : IsAffine F.Y := isAffine_of_isAffineHom F.inclusion
  have hint : IsIntegral T := hq.integral
  have hnt : IsNoetherian T := by
    obtain ⟨e, _⟩ := hq
    have := noetherian (AffineSpace (Fin c) F.Y ↘ F.Y)
    exact noetherian e.inv
  have hflat : Flat (j ≫ pullback.snd Z.hom affineLine.hom) := by
    have hs : u ≫ pullback.snd X.hom affineLine.hom = pullback.snd Z.hom affineLine.hom :=
      pullback.lift_snd _ _ _
    rw [← hs, ← Category.assoc, ← sq.w, Category.assoc]
    have := hq.flat
    exact Flat.comp _ _
  have hdim : Order.height (genericPoint T) = ↑(d + c) + 1 := by
    rw [hq.generic_height, F.dimension, Nat.cast_add, add_right_comm]
  have hnf (a : ℂ) : IsNoetherian (pullback j (parameterSection Z a)) :=
    noetherian (pullback.snd j (parameterSection Z a))
  let G : FlatFamily Z (d + c) :=
    { Y := T
      inclusion := j
      isFlat := hflat
      dimension := hdim
      fibresNoetherian := hnf }
  exact ⟨G, fun a => fibre_square p sq _ _ (parameter_natural p a)⟩

end MathlibExt.AlgebraicGeometry.POTCylinder
