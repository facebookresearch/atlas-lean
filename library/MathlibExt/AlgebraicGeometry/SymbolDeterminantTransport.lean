/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SymbolAdaptedBases

/-!
# Transport of determinant vectors

On an invertible determinant module it suffices to check an equality of maps
on the wedge of a basis. This also handles the contravariance of the odd factors. The generator
argument follows `CanonicalKoszulDeterminantsEvaluationIndependent`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants

open BoundedProjectiveDeterminants ProjectiveDeterminantModules
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {r : ℕ}

/-- For a basis indexed by a finite ordinal over a field, its top exterior
coordinate evaluates to one on its wedge. -/
theorem coordinate_basisWedge (b : Module.Basis (Fin r) K V)
    (h : ExteriorAlgebra.ιMulti K r b ∈ determinantSubmodule K V) :
    basisCoordinate K b (basisWedge K b h) = 1 := by
  have hb : b.ExteriorAlgebra Finset.univ = ExteriorAlgebra.ιMulti K r b := by
    rw [ExteriorAlgebra.basis_apply_ofCard b (Finset.card_fin r)]
    change ExteriorAlgebra.ιMulti K r
      (b ∘ (Finset.univ.orderEmbOfFin (Finset.card_fin r))) = _
    rw [(Finset.univ.orderEmbOfFin (Finset.card_fin r)).strictMono.eq_id]
    rfl
  change b.ExteriorAlgebra.coord Finset.univ (ExteriorAlgebra.ιMulti K r b) = 1
  rw [← hb]
  simp

/-- For an invertible module over a field, linear maps agreeing on a vector
with coordinate one agree everywhere, by `Module.Invertible.tmul_comm`. -/
theorem ext_on_vector [Module.Invertible K V] {v : V} (u : Module.Dual K V) (hu : u v = 1)
    {f g : V →ₗ[K] W} (h : f v = g v) : f = g := by
  ext x
  have hx : u x • v = x := by
    let q := TensorProduct.lift (u.smulRight (LinearMap.id : V →ₗ[K] V))
    simpa [q, hu] using congrArg q (Module.Invertible.tmul_comm (m₁ := x) (m₂ := v))
  rw [← hx, map_smul, map_smul, h]

/-- An automorphism of determinant one of a finite dimensional vector space
with invertible determinant module acts trivially on that module. -/
theorem determinantEquiv_one [Module.Finite K V] [Module.Invertible K (determinantModule K V)]
    (e : V ≃ₗ[K] V) (he : LinearMap.det e.toLinearMap = 1) :
    determinantEquiv e = LinearEquiv.refl K _ := by
  let b := Module.finBasis K V
  apply LinearEquiv.toLinearMap_injective
  apply ext_on_vector _ (coordinate_basisWedge b (basis_mem_determinant b))
  apply Subtype.ext
  change ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.ιMulti K _ b) =
    ExteriorAlgebra.ιMulti K _ b
  rw [ExteriorAlgebra.map_apply_ιMulti]
  let a := ExteriorAlgebra.ιMulti K (Module.finrank K V) (M := V)
  have ha : a = b.det.smulRight (a b) := by
    apply b.ext_alternating
    intro i hi
    let σ := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change a (b ∘ σ) = (b.det.smulRight (a b)) (b ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  change a (e.toLinearMap ∘ b) = a b
  conv_lhs => rw [ha]
  change b.det (e.toLinearMap ∘ b) • a b = a b
  rw [Module.Basis.det_comp, he, Module.Basis.det_self, one_mul, one_smul]

private theorem wedge_map (b : Module.Basis (Fin r) K V) (e : V ≃ₗ[K] W) :
    determinantEquiv e (basisWedge K b (basis_mem_determinant b)) =
      basisWedge K (b.map e) (basis_mem_determinant _) := by
  apply Subtype.ext
  change ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.ιMulti K _ b) =
    ExteriorAlgebra.ιMulti K _ (b.map e)
  rw [ExteriorAlgebra.map_apply_ιMulti]
  rfl

private theorem coordinate_map [Module.Invertible K (determinantModule K W)]
    (b : Module.Basis (Fin r) K V) (e : V ≃ₗ[K] W) :
    (determinantEquiv e).symm.dualMap (basisCoordinate K b) = basisCoordinate K (b.map e) := by
  apply ext_on_vector _ (coordinate_basisWedge (b.map e) (basis_mem_determinant _))
  change basisCoordinate K b ((determinantEquiv e).symm _) = _
  rw [coordinate_basisWedge, ← wedge_map, LinearEquiv.symm_apply_apply, coordinate_basisWedge]

variable {C D : Complex K} (e : C.cochain ≅ D.cochain)

private theorem cast_apply {U U' V V' : ModuleCat.{0} K} (h : U = U') (h' : V = V')
    (f : U' ≅ V') (x : U') (y : V') (hf : f.hom x = y)
    (a : (U' ≅ V') = (U ≅ V)) (b : (U' : Type) = U) (c : (V' : Type) = V) :
    (cast a f).hom (cast b x) = cast c y := by
  subst U V
  exact hf

private theorem term_transport [ProjectiveSources K] (B : FreeBases K C) (i : ℤ) :
    (termIso K C D e i).hom (termVector K C B i) = termVector K D (B.transport e) i := by
  have : Module.Invertible K (determinantModule K (D.cochain.X i)) :=
    ProjectiveSources.invertible (D.cochain.X i) inferInstance inferInstance
  by_cases h : Even i
  · simp only [termIso, termVector, dite_eq_left h]
    refine cast_apply (by simp [term, h]) (by simp [term, h]) _ _ _ ?_ _ _ _
    exact wedge_map _ _
  · simp only [termIso, termVector, dite_eq_right h]
    refine cast_apply (by simp [term, h]) (by simp [term, h]) _ _ _ ?_ _ _ _
    exact coordinate_map _ _

private theorem transport_list
    (x : ∀ i, term K C i) (y : ∀ i, term K D i)
    (u : ∀ is, tensorTerms K C is) (v : ∀ is, tensorTerms K D is)
    (hu : u [] = (1 : K)) (hv : v [] = (1 : K))
    (hx : ∀ i is, u (i :: is) = x i ⊗ₜ[K] u is)
    (hy : ∀ i is, v (i :: is) = y i ⊗ₜ[K] v is)
    (h : ∀ i, (termIso K C D e i).hom (x i) = y i) :
    (determinantIso K C D e).hom (u (degrees K C)) = v (degrees K D) := by
  have aux (is) : (tensorTermsIso K C D e is).hom (u is) = v is := by
    induction is with
    | nil => rw [hu, hv]; rfl
    | cons i is ih =>
      rw [hx, hy]
      change (termIso K C D e i).hom (x i) ⊗ₜ[K] (tensorTermsIso K C D e is).hom (u is) = _
      rw [h, ih]
  have cast_v {is js} (q : is = js) :
      (eqToHom (congrArg (tensorTerms K D) q)) (v is) = v js := by
    subst js
    rfl
  change (eqToHom (congrArg (tensorTerms K D) (degrees_eq_of_iso K C D e)))
    ((tensorTermsIso K C D e _).hom (u _)) = _
  rw [aux, cast_v (degrees_eq_of_iso K C D e)]

/-- For bounded finite projective complexes over a field with the determinant
invertibility hypothesis, a cochain isomorphism transports the acyclic torsion
of any adapted bases to the torsion of their transported bases. -/
theorem acyclicTorsion_transport [ProjectiveSources K] (B : AdaptedBases K C) :
    (determinantIso K C D e).hom (acyclicTorsion K C B) =
      acyclicTorsion K D (B.transport e) := by
  unfold acyclicTorsion determinantVector
  rw [B.transport_asFree]
  exact transport_list e (termVector K C B.asFree) (termVector K D (B.asFree.transport e))
    _ _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (term_transport e B.asFree)

private theorem determinant_square {U : Type} [AddCommGroup U] [Module K U]
    [Module.Finite K V] [Module.Invertible K (determinantModule K V)]
    (u : V ≃ₗ[K] W) (v : W ≃ₗ[K] U) (w : V ≃ₗ[K] U)
    (h : LinearMap.det (u.trans (v.trans w.symm)).toLinearMap = 1)
    (x : determinantModule K V) :
    determinantEquiv v (determinantEquiv u x) = determinantEquiv w x := by
  apply (determinantEquiv w).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  have hx := DFunLike.congr_fun (determinantEquiv_one _ h) x
  apply Subtype.ext
  change ExteriorAlgebra.map w.symm.toLinearMap
    (ExteriorAlgebra.map v.toLinearMap (ExteriorAlgebra.map u.toLinearMap x.val)) = x.val
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map]
  exact congrArg Subtype.val hx

variable {m : ℕ} {Q : Finset (Fin m) → Complex K} (E : SumExactSources K Q)
  (T : TermAssembly K C Q) (T' : TermAssembly K D Q) (B : FreeSubsetBases K Q)

private theorem term_assembly [ProjectiveSources K] (i : ℤ)
    (h : LinearMap.det (e.hom.f i ≫ (T'.termIso i).hom ≫ (T.termIso i).inv).hom = 1) :
    (termIso K C D e i).hom (assembledTermVector K C Q E T B i) =
      assembledTermVector K D Q E T' B i := by
  have : Module.Invertible K (determinantModule K (C.cochain.X i)) :=
    ProjectiveSources.invertible (C.cochain.X i) inferInstance inferInstance
  let u := (HomologicalComplex.Hom.isoApp e i).toLinearEquiv
  let v := determinantEquiv u
  let l := (termAssemblyDeterminant K C Q E T i).toLinearEquiv
  let l' := (termAssemblyDeterminant K D Q E T' i).toLinearEquiv
  have hx (x) : l' (v x) = l x :=
    congrArg (sumDeterminant K Q E i (subsets m)).toLinearEquiv
      (determinant_square u (T'.termIso i).toLinearEquiv (T.termIso i).toLinearEquiv h x)
  by_cases hi : Even i
  · simp only [termIso, assembledTermVector, dite_eq_left hi]
    refine cast_apply (by simp [term, hi]) (by simp [term, hi]) _ _ _ ?_ _ _ _
    change v (l.symm _) = l'.symm _
    apply l'.injective
    rw [hx, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · simp only [termIso, assembledTermVector, dite_eq_right hi]
    refine cast_apply (by simp [term, hi]) (by simp [term, hi]) _ _ _ ?_ _ _ _
    apply LinearMap.ext
    intro x
    change sumCoordinate K Q B i (subsets m) (l (v.symm x)) =
      sumCoordinate K Q B i (subsets m) (l' x)
    rw [← hx, LinearEquiv.apply_symm_apply]

/-- For two assemblies with common subset complexes and exact comparisons
over a field with invertible determinants, a cochain isomorphism of determinant
one in each pair of assembly coordinates carries the assembled vector for any
fixed family of subset bases to the assembled vector in the second complex. -/
theorem assembledVector_transport [ProjectiveSources K]
    (h : ∀ i, LinearMap.det (e.hom.f i ≫ (T'.termIso i).hom ≫ (T.termIso i).inv).hom = 1) :
    (determinantIso K C D e).hom (assembledVector K C Q E T B) =
      assembledVector K D Q E T' B :=
  transport_list e (assembledTermVector K C Q E T B) (assembledTermVector K D Q E T' B)
    (assembledTensorVector K C Q E T B) (assembledTensorVector K D Q E T' B)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun i ↦ term_assembly e E T T' B i (h i))

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants
