/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.AffineFamilyMaps
public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.ResidueFrames
public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.PrescribedParameters
import Mathlib.RingTheory.KrullDimension.Zero

/-!
# A fixed frame at the closed fibre

Start at a rational point of the Hilbert representative. On the projective
surface pick an affine chart, two parameters and a tuple of functions forming
a basis on the fibre. Keep all these choices fixed over every local test.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

open CategoryTheory _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {n : ℕ}
    {M : HilbertPointsModel X n}

/-- Choices at a rational point of the Hilbert representative. Functions
on a formally smooth affine open give a basis of the fibre algebra.
Two further functions generate that algebra and give tangent coordinates
on the open at all rational points of the fibre. -/
structure SurfaceChart (M : HilbertPointsModel X n) (h : testSpec k k ⟶ M.H) where
  /-- Coordinate ring of the ambient open. -/
  A : Type u
  [ringA : CommRing A]
  [scalarA : Algebra k A]
  [smooth : Algebra.FormallySmooth k A]
  /-- The map of the open into the surface. -/
  j : Spec (.of A) ⟶ X.left
  [openImmersion : IsOpenImmersion j]
  /-- The open is a chart over the ground field. -/
  over : j ≫ X.hom = Spec.algebraMap k A
  /-- Coordinate ring of the fibre. -/
  B : Type u
  [ringB : CommRing B]
  [scalarB : Algebra k B]
  /-- Restriction to the fibre. -/
  a : A →ₐ[k] B
  /-- This presentation gives the chosen map. -/
  family : Realizes M j h a
  /-- A frame for the fibre. -/
  b : B ≃ₗ[k] (Fin n → k)
  /-- Lifts of the basis vectors to the chart. -/
  w : Fin n → A
  /-- The chosen frame makes these functions the standard basis. -/
  basis : ∀ i, b (a (w i)) = Pi.single i 1
  /-- First coordinate function. -/
  x : A
  /-- Second coordinate function. -/
  y : A
  /-- The two functions generate the full fibre algebra. -/
  generate : Algebra.adjoin k ({a x, a y} : Set B) = ⊤
  /-- Evaluation on the functions gives coordinates on the ambient
  tangent space at every rational point of this fibre. -/
  coordinates : ∀ e : B →ₐ[k] k, Function.Bijective (evalPair (e.comp a) x y)

attribute [instance] SurfaceChart.ringA SurfaceChart.scalarA SurfaceChart.smooth
  SurfaceChart.openImmersion SurfaceChart.ringB SurfaceChart.scalarB

/-- Any rational point of the Hilbert representative of a projective,
smooth surface over an infinite algebraically closed field admits such
choices, by `PointSubscheme.exists_affine_chart` and
`exists_generating_parameters`. This includes the empty subscheme. -/
lemma HilbertPointsModel.nonempty_surfaceChart [IsAlgClosed k] [Infinite k]
    [SmoothOfRelativeDimension 2 X.hom] (M : HilbertPointsModel X n) (proj : IsProjective X)
    (h : testSpec k k ⟶ M.H) : Nonempty (SurfaceChart M h) := by
  obtain ⟨F, rfl⟩ := M.classify_surjective _ h
  have : Finite (testSpec k k).left := inferInstanceAs (Finite (PrimeSpectrum k))
  obtain ⟨A, hA, hk, j, hj, he, hr⟩ := F.exists_affine_chart proj
  have hs : SmoothOfRelativeDimension 2 (Spec.algebraMap k A) := by
    rw [← show j ≫ X.hom = Spec.algebraMap k A from he]
    exact smoothOfRelativeDimension_comp (n := 0) (m := 2) j X.hom
  have hs' : _root_.AlgebraicGeometry.Smooth (Spec.algebraMap k A) :=
    SmoothOfRelativeDimension.smooth 2 _
  have : Algebra.Smooth k A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @_root_.AlgebraicGeometry.Smooth)
      (φ := CommRingCat.ofHom (algebraMap k A))).mp hs')
  obtain ⟨P⟩ := F.affinePresentation_nonempty j he hr
  have hP := P.restrict_surjective
  obtain @⟨B, hB, base, scalar, tower, hfin, hfree, rank, a, e, hp, ha⟩ := P
  have hbase : scalar = base := by
    apply Algebra.algebra_ext
    intro c
    exact @IsScalarTower.algebraMap_apply k k B _ _ _ _ base scalar tower c
  subst scalar
  change Function.Surjective a at hP
  obtain ⟨x, y, hg, hc⟩ := exists_generating_parameters a hP fun t ↦
    finrank_pointDerivations_of_smooth _ 2 hs
  let b := (Module.finBasisOfFinrankEq k B rank).equivFun
  choose w hw using fun i ↦ hP (b.symm (Pi.single i 1))
  exact ⟨⟨A, j, he, B, a, ⟨F, e, rfl, hp, ha⟩, b, w, fun i ↦ by rw [hw, b.apply_symm_apply],
    x, y, hg, hc⟩⟩

namespace SurfaceChart

variable {h : testSpec k k ⟶ M.H} (c : SurfaceChart M h)

/-- Multiplication by the two coordinate functions in the fixed basis,
together with the coordinates of the unit. -/
def triple : MatrixTriple k n := MatrixTriple.ofFrame c.b (c.a c.x) (c.a c.y)

/-- The triple of the closed fibre is cyclic because the two chosen
functions generate the fibre algebra. -/
lemma cyclic : c.triple.Cyclic :=
  (MatrixTriple.represents_ofFrame _ _ _).cyclic c.generate

/-- The two multiplication matrices on the closed fibre commute. -/
lemma commute : Commute c.triple.X c.triple.Y :=
  (MatrixTriple.represents_ofFrame _ _ _).commute

variable {R : Type u} [CommRing R] [Algebra k R]

/-- A framed realization over an augmented test algebra. The chosen basis
lifts that of the closed fibre, with the images of the fixed functions given
by the columns of `T`. Its multiplication matrices and unit are `t`. -/
structure Witness (c : SurfaceChart M h) (p : R →ₐ[k] k) (f : testSpec k R ⟶ M.H)
    (T : Matrix (Fin n) (Fin n) R) (t : MatrixTriple R n) where
  /-- Coordinate ring of the total space. -/
  B : Type u
  [ring : CommRing B]
  [base : Algebra R B]
  [scalar : Algebra k B]
  [tower : IsScalarTower k R B]
  /-- Restriction of functions to the family. -/
  a : c.A →ₐ[k] B
  /-- The frame on the coordinate ring. -/
  b : B ≃ₗ[R] (Fin n → R)
  /-- The family is classified by the given map. -/
  family : Realizes M c.j f a
  /-- The two multiplication operators in this frame and the unit. -/
  represents : t.Represents b (a c.x) (a c.y)
  /-- Images of the basis functions of the closed fibre. -/
  columns : ∀ i, b (a (c.w i)) = T.col i
  /-- The map on functions induced by inclusion of the closed fibre. -/
  g : B →ₐ[k] c.B
  /-- The restriction map agrees with the one on the closed fibre. -/
  restrict : g.comp a = c.a
  /-- The chosen frame reduces to the original one. -/
  reduce : ∀ z, c.b (g z) = p ∘ b z

attribute [instance] Witness.ring Witness.base Witness.scalar Witness.tower

/-- A framed realization reduces to the prescribed matrix triple,
by `MatrixTriple.Represents.map_eq`. -/
lemma Witness.map_eq {c : SurfaceChart M h} {p : R →ₐ[k] k} {f : testSpec k R ⟶ M.H}
    {T : Matrix (Fin n) (Fin n) R} {t : MatrixTriple R n} (u : c.Witness p f T t) :
    t.map p.toRingHom = c.triple :=
  u.represents.map_eq (MatrixTriple.represents_ofFrame _ _ _) _ u.g.toRingHom u.reduce
    (DFunLike.congr_fun u.restrict c.x) (DFunLike.congr_fun u.restrict c.y)

/-- Over a finite local test every deformation of the fixed point gives
a matrix triple for each prescribed frame matrix reducing to the identity.
This uses `frame_with_columns` and the common affine neighborhood. -/
lemma exists_triple [Module.Finite k R] [IsLocalRing R]
    (p : R →ₐ[k] k) (f : testSpec k R ⟶ M.H) (hf : testMap p ≫ f = h)
    (T : Matrix (Fin n) (Fin n) R) (ht : p.toRingHom.mapMatrix T = 1) :
    ∃ t : MatrixTriple R n, Nonempty (c.Witness p f T t) := by
  obtain ⟨F, rfl⟩ := M.classify_surjective _ f
  have : IsArtinianRing R := isArtinian_of_tower k inferInstance
  have : Surjective (testMap p).left := by
    have : Subsingleton (testSpec k R).left := inferInstanceAs (Subsingleton (PrimeSpectrum R))
    exact ⟨fun z ↦ ⟨(⊥ : PrimeSpectrum k), Subsingleton.elim _ z⟩⟩
  have hr : Set.range F.ambient ⊆ Set.range c.j := by
    obtain ⟨G, e, he, _, ha⟩ := c.family
    rw [← M.range_ambient_eq G F (testMap p) (he.trans hf.symm)]
    rintro _ ⟨z, rfl⟩
    refine ⟨(Spec.map (CommRingCat.ofHom c.a.toRingHom)) (e.inv z), ?_⟩
    have hh := congrArg (fun d ↦ (e.inv ≫ d) z) ha.symm
    rwa [Iso.inv_hom_id_assoc] at hh
  obtain ⟨P⟩ := F.affinePresentation_nonempty c.j c.over hr
  have hP : Realizes M c.j (M.classify F) P.restrict :=
    ⟨F, P.iso, rfl, P.projection, P.ambient⟩
  obtain ⟨g, hg, ha⟩ := hP.exists_map c.family p hf
  let u : P.B →ₛₗ[p.toRingHom] (Fin n → k) :=
    { toFun z := c.b (g z)
      map_add' := by intros; simp
      map_smul' r z := by
        change c.b (g (r • z)) = p r • c.b (g z)
        rw [Algebra.smul_def, map_mul, hg, ← Algebra.smul_def, map_smul] }
  have hu (i) : u (P.restrict (c.w i)) = Pi.single i 1 := by
    change c.b (g.comp P.restrict (c.w i)) = _
    rw [ha, c.basis]
  obtain ⟨b, hw, hb⟩ := frame_with_columns p P.rank u _ hu T ht
  exact ⟨_, ⟨⟨P.B, P.restrict, b, hP, MatrixTriple.represents_ofFrame _ _ _, hw, g, ha, hb⟩⟩⟩

end SurfaceChart

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
