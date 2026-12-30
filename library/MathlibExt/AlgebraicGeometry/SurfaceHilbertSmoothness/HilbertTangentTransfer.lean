/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.AffineTestAlgebras
import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.DualMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The tangent dimension of the Hilbert representative

Keep the infinitesimal changes of frame as independent variables. The framed
correspondence is linear on tangent spaces by testing on a square-zero ideal
with two components and applying arbitrary linear forms to them. The
additional matrix of frame variables contributes the square of the length
on the Hilbert side of the dimension equality.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

open CategoryTheory _root_.AlgebraicGeometry Algebra TrivSqZeroExt

universe u

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {n : ℕ}
    {X : Over (Spec (.of k))} {M : HilbertPointsModel X n}

namespace SurfaceChart

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Scalar or vector-valued infinitesimal changes of the affine point and
its frame. -/
private abbrev Input (a : A →ₐ[k] k) (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) :=
  PointDerivations k A a V × Matrix (Fin n) (Fin n) V

variable [Module kᵐᵒᵖ V] [IsCentralScalar k V] [Module kᵐᵒᵖ W] [IsCentralScalar k W]

/-- A trivial square-zero extension of a field is local, by
`TrivSqZeroExt.isUnit_iff_isUnit_fst` and `IsLocalRing.of_isUnit_or_isUnit_one_sub_self`. -/
private lemma test_local : IsLocalRing (TrivSqZeroExt k V) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z ↦ by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst, fst_sub, fst_one]
    exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

attribute [local instance] test_local

variable {a : A →ₐ[k] k} {j : testSpec k A ⟶ M.H}

/-- A point derivation gives a lift of a scalar point to a trivial square-zero
extension by the product rule `TrivSqZeroExt.snd_mul`. -/
private def testHom (d : PointDerivations k A a V) : A →ₐ[k] TrivSqZeroExt k V where
  toFun z := (a z, d.val z)
  map_zero' := TrivSqZeroExt.ext (map_zero a) (map_zero d.val)
  map_one' := TrivSqZeroExt.ext (map_one a) (PointDerivations.apply_one d.property)
  map_add' z w := TrivSqZeroExt.ext (map_add a z w) (map_add d.val z w)
  map_mul' z w := TrivSqZeroExt.ext (map_mul a z w) (by
    change d.val (z * w) = a z • d.val w + MulOpposite.op (a w) • d.val z
    rw [op_smul_eq_smul]
    exact d.property _ _)
  commutes' r := TrivSqZeroExt.ext (PointDerivations.ev_apply_algebraMap a r)
    (PointDerivations.apply_algebraMap d.property r)

/-- Add the specified infinitesimal change to the identity frame. -/
private def testFrame (T : Matrix (Fin n) (Fin n) V) :
    Matrix (Fin n) (Fin n) (TrivSqZeroExt k V) :=
  Matrix.of fun i j ↦ ((1 : Matrix (Fin n) (Fin n) k) i j, T i j)

/-- Change coefficients of the point derivation and frame matrix by the
same linear map, using `PointDerivations.map`. -/
private def pushInput (l : V →ₗ[k] W) (d : Input a V n) : Input a W n :=
  (PointDerivations.map a l d.1, d.2.map l)

variable (c : SurfaceChart M (testMap a ≫ j))

/-- Use `SurfaceChart.exists_triple` to realize the infinitesimal changes
of point and frame as a triple over any finite dimensional square-zero test. -/
private lemma witness_input [Module.Finite k V] (d : Input a V n) :
    ∃ t, Nonempty (c.Witness (fstHom k k V) (testMap (testHom d.1) ≫ j) (testFrame d.2) t) := by
  have : Module.Finite k (TrivSqZeroExt k V) := inferInstanceAs (Module.Finite k (k × V))
  apply c.exists_triple
  · rw [← Category.assoc, ← testMap_comp]
    rfl
  · rfl

/-- Select a triple representing the two infinitesimal changes. -/
private def inputTriple [Module.Finite k V] (d : Input a V n) :
    MatrixTriple (TrivSqZeroExt k V) n :=
  (c.witness_input d).choose

/-- Naturality of the triples in a linear map on the square-zero ideal,
by `Witness.map_backward`. -/
private lemma inputTriple_natural [Module.Finite k V] [Module.Finite k W]
    (l : V →ₗ[k] W) (d : Input a V n) :
    (c.inputTriple d).map (TrivSqZeroExt.map l).toRingHom = c.inputTriple (pushInput l d) := by
  obtain ⟨u⟩ := (c.witness_input d).choose_spec
  obtain ⟨v⟩ := (c.witness_input (pushInput l d)).choose_spec
  refine u.map_backward v rfl (TrivSqZeroExt.map l) ?_ ?_
  · rw [← Category.assoc, ← testMap_comp]
    have he : (TrivSqZeroExt.map l).comp (testHom d.1) = testHom (pushInput l d).1 := by
      apply AlgHom.ext
      intro z
      exact TrivSqZeroExt.ext (fst_map _ _) (snd_map _ _)
    rw [he]
  · exact Matrix.ext fun i j ↦ TrivSqZeroExt.ext (fst_map _ _) (snd_map _ _)

local notation "E" => Matrix (Fin n) (Fin n) k

/-- A pair of scalar tangent inputs supplies a single test with a
two-dimensional square-zero ideal. -/
private def pairInput (d e : Input a k n) : Input a (k × k) n :=
  (⟨d.1.val.prod e.1.val, fun x y ↦ Prod.ext (d.1.property x y) (e.1.property x y)⟩,
    Matrix.of fun i j ↦ (d.2 i j, e.2 i j))

/-- Compatibility with any linear form on a two-dimensional square-zero
ideal proves linearity of the scalar correspondence. -/
private lemma direction_linear (d e : Input a k n) (r s : k) :
    (c.inputTriple (r • d + s • e)).direction =
      r • (c.inputTriple d).direction + s • (c.inputTriple e).direction := by
  let l : (k × k) →ₗ[k] k := r • LinearMap.fst _ _ _ + s • LinearMap.snd _ _ _
  have h : pushInput l (pairInput d e) = r • d + s • e := rfl
  have hd : pushInput (LinearMap.fst k k k) (pairInput d e) = d := rfl
  have he : pushInput (LinearMap.snd k k k) (pairInput d e) = e := rfl
  have hl := c.inputTriple_natural l (pairInput d e)
  have h₁ := c.inputTriple_natural (LinearMap.fst k k k) (pairInput d e)
  have h₂ := c.inputTriple_natural (LinearMap.snd k k k) (pairInput d e)
  rw [h] at hl
  rw [hd] at h₁
  rw [he] at h₂
  rw [← hl, ← h₁, ← h₂]
  ext <;> simp [MatrixTriple.direction, MatrixTriple.map, l]

/-- The linear map from infinitesimal changes of the affine point and
its frame to the kernel of the variation together with the free vector.
It lands there by `MatrixTriple.commute_iff_direction`. -/
private def tangentMap : Input a k n →ₗ[k] c.triple.variation.ker × (Fin n → k) where
  toFun d := (⟨(c.inputTriple d).direction.1, by
    obtain ⟨u⟩ := (c.witness_input d).choose_spec
    exact (c.triple.commute_iff_direction c.commute _ u.map_eq).mp u.represents.commute⟩,
      (c.inputTriple d).direction.2)
  map_add' d e := by
    have h := c.direction_linear d e 1 1
    simp only [one_smul] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h₁) h₂
  map_smul' r d := by
    have h := c.direction_linear d d r 0
    simp only [zero_smul, add_zero] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h₁) h₂

variable [IsAlgClosed k] [IsOpenImmersion j.left]

/-- Equality of the variation and generator direction gives equality
of both components of the input by `Witness.map_forward` over the identity. -/
private lemma tangentMap_injective : Function.Injective c.tangentMap := by
  intro d e he
  obtain ⟨u⟩ := (c.witness_input d).choose_spec
  obtain ⟨v⟩ := (c.witness_input e).choose_spec
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  have h₃ := congrArg Subtype.val h₁
  have H : (c.inputTriple d).direction = (c.inputTriple e).direction :=
    Prod.ext h₃ h₂
  have : Module.Finite k (TrivSqZeroExt k k) := inferInstanceAs (Module.Finite k (k × k))
  have ht := MatrixTriple.ext_direction (u.map_eq.trans v.map_eq.symm) H
  have ⟨hf, hT⟩ := u.map_forward v (AlgHom.id k (DualNumber k)) rfl ht
  rw [testMap_id, Category.id_comp] at hf
  have hde : testHom d.1 = testHom e.1 := testMap_comp_injective j hf
  refine Prod.ext (Subtype.ext (LinearMap.ext fun z ↦ ?_)) (Matrix.ext fun i j ↦ ?_)
  · exact congrArg (fun b ↦ snd (b z)) hde
  · exact congrArg (fun U ↦ snd (U i j)) hT

omit [IsAlgClosed k] in
/-- Every algebra homomorphism to dual numbers over a rational point
is given by a scalar point derivation, by `TrivSqZeroExt.snd_mul`. -/
private lemma exists_testHom (b : A →ₐ[k] DualNumber k) (hb : (fstHom k k k).comp b = a) :
    ∃ d : PointDerivations k A a k, testHom d = b := by
  have he (z) : fst (b z) = a z := DFunLike.congr_fun hb z
  let d := (sndHom k k).comp b.toLinearMap
  have hd : d ∈ PointDerivations k A a k := by
    intro x y
    change (b (x * y)).snd = a x • (b y).snd + a y • (b x).snd
    rw [map_mul, snd_mul, op_smul_eq_smul, he, he]
  exact ⟨⟨d, hd⟩, AlgHom.ext fun z ↦ TrivSqZeroExt.ext (he z).symm rfl⟩

/-- Every commuting dual-number lift in the fixed fibre is the image of
some tangent input. Use `exists_deformation` to reconstruct the family and
`exists_testMap_of_comp` to put it in the given affine open. -/
private lemma exists_input [IsSeparated X.hom] (w : MatrixTriple (DualNumber k) n)
    (hw : w.map (fstHom k k k).toRingHom = c.triple) (hc : Commute w.X w.Y) :
    ∃ d : Input a k n, c.inputTriple d = w := by
  have : Module.Finite k (DualNumber k) := inferInstanceAs (Module.Finite k (k × k))
  obtain ⟨f, T, hf, hT, ⟨u⟩⟩ := c.exists_deformation (fstHom k k k) w hw hc
  obtain ⟨b, hb, he⟩ := exists_testMap_of_comp j _ f a hf
  obtain ⟨d, rfl⟩ := exists_testHom b he
  let x : Input a k n := (d, T.map snd)
  obtain ⟨v⟩ := (c.witness_input x).choose_spec
  have h1 : testFrame x.2 = T := Matrix.ext fun i j ↦
    TrivSqZeroExt.ext (congrArg (fun U ↦ U i j) hT.symm) rfl
  exact ⟨x, v.map_backward u rfl (AlgHom.id k (DualNumber k))
    (by rw [testMap_id, Category.id_comp]; exact hb) h1⟩

/-- The framed tangent map is surjective by
`MatrixTriple.exists_direction` and reconstruction on the affine chart. -/
private lemma tangentMap_surjective [IsSeparated X.hom] : Function.Surjective c.tangentMap := by
  rintro ⟨v, z⟩
  obtain ⟨w, hw, hd⟩ := c.triple.exists_direction (v.val, z)
  have hc := (c.triple.commute_iff_direction c.commute _ hw).mpr (by rw [hd]; exact v.property)
  obtain ⟨d, rfl⟩ := c.exists_input w hw hc
  have h₁ := congrArg Prod.fst hd
  have h₂ := congrArg Prod.snd hd
  exact ⟨d, Prod.ext (Subtype.ext h₁) h₂⟩

/-- For a chart at a rational point of a Hilbert representative on a
separated ambient scheme over an algebraically closed field, its tangent
space on the affine open `j` has dimension twice the length. Cancel the
frame variables using `MatrixTriple.finrank_ker_variation`. -/
lemma finrank_pointDerivations [IsSeparated X.hom] (c : SurfaceChart M (testMap a ≫ j)) :
    Module.finrank k (PointDerivations k A a k) = 2 * n := by
  let e := LinearEquiv.ofBijective c.tangentMap
    ⟨c.tangentMap_injective, c.tangentMap_surjective⟩
  have : Module.Finite k (Input a k n) := Module.Finite.equiv e.symm
  have : Module.Finite k (PointDerivations k A a k) := Module.Finite.of_surjective
    (LinearMap.fst k (PointDerivations k A a k) E) (fun d ↦ ⟨(d, 0), rfl⟩)
  have : Module.Free k (PointDerivations k A a k) :=
    Module.Free.of_divisionRing k ↥(PointDerivations k A a k)
  have he := e.finrank_eq
  change Module.finrank k (PointDerivations k A a k × E) =
    Module.finrank k (c.triple.variation.ker × (Fin n → k)) at he
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one, c.triple.finrank_ker_variation c.cyclic c.commute,
    Module.finrank_fin_fun] at he
  omega

end SurfaceChart

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
