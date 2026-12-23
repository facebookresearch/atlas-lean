/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HitchinFamilyMap.BaseChange
import MathlibExt.AlgebraicGeometry.GenericSectionMaps
public import MathlibExt.AlgebraicGeometry.HitchinFamilyCoefficients
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The normalized Hitchin coefficient map

For a smooth proper complex curve `C`, a coefficient chart `B`, and a Higgs family `E` over an
arbitrary complex parameter scheme `T`, `hitchinFamilyMap` constructs a morphism from `T` to
`coefficientSpace B`. Its coordinates expand the supplied sections `K : CharacteristicSections E`
in the bases of `B`, after transport by the supplied
`P : PullbackPowers (prod.fst : prod C T ⟶ C).left`. No reducedness of `T` is required.

## References

* [N. Hitchin, *Stable bundles and integrable systems*
  (§4)][hitchin1987stable] (not read; unverified).
* [M. A. de Cataldo, T. Hausel and L. Migliorini, *Topology of Hitchin systems and Hodge theory of
  character varieties: the case A₁*
  ((1.3.1)–(1.3.5))][deCataldoHauselMigliorini2010v2] (not read; unverified).
-/

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.GenericSectionMaps (homSection_sectionHom sectionHom_homSection)
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullbackOn)

public noncomputable section

variable {T Z : Scheme.{0}} (p : Z ⟶ T) {N : Z.Modules}

private abbrev value (s : Section N) (U : Z.Opens) : Γ(N, U) :=
  s.app U (1 : Γ(Z, U))

variable {D : Type} [Fintype D] (b : D → Section N)

private def combineAt (U : T.Opens) (a : D → Γ(T, U)) : Γ(N, p ⁻¹ᵁ U) :=
  ∑ i, p.app U (a i) • value (b i) (p ⁻¹ᵁ U)

private theorem combineAt_res {U V : T.Opens} (h : U ≤ V) (a : D → Γ(T, V)) :
    N.presheaf.map ((Opens.map p.base).map (homOfLE h)).op (combineAt p b V a) =
      combineAt p b U (fun i ↦ T.presheaf.map (homOfLE h).op (a i)) := by
  unfold combineAt
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Scheme.Modules.map_smul]
  exact congrArg₂ (· • ·) (congrArg (fun f : Γ(T, V) ⟶ Γ(Z, p ⁻¹ᵁ U) ↦ f (a i))
    (p.naturality (homOfLE h).op).symm)
    ((N.unitHomEquiv (b i)).property ((Opens.map p.base).map (homOfLE h)).op)

private theorem sections_glue (a : (U : T.affineOpens) → Γ(T, U.1))
    (h : ∀ (U V : T.affineOpens) (i : U.1 ≤ V.1),
      T.presheaf.map (homOfLE i).op (a V) = a U) :
    ∃ s : Γ(T, ⊤), ∀ U : T.affineOpens, T.presheaf.map U.1.leTop.op s = a U := by
  apply ExistsUnique.exists
  apply T.sheaf.existsUnique_gluing' (fun U : T.affineOpens ↦ U.1) ⊤ (fun U ↦ U.1.leTop)
    (iSup_affineOpens_eq_top T).ge
  intro U V
  apply T.IsSheaf.section_ext
  intro x hx
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hle⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open hx (U.1 ⊓ V.1).isOpen
  refine ⟨W, hle, hxW, ?_⟩
  change T.presheaf.map _ (T.presheaf.map _ (a U)) = T.presheaf.map _ (T.presheaf.map _ (a V))
  simp only [← CommRingCat.comp_apply, ← Functor.map_comp]
  exact (h ⟨W, hW⟩ U (hle.trans inf_le_left)).trans (h ⟨W, hW⟩ V (hle.trans inf_le_right)).symm

private theorem exists_global_expansion (s : Section N)
    (h : ∀ U : T.affineOpens, Function.Bijective (combineAt p b U.1)) :
    ∃ a, combineAt p b ⊤ a = value s (p ⁻¹ᵁ ⊤) := by
  choose a ha using fun U : T.affineOpens ↦ (h U).surjective (value s (p ⁻¹ᵁ U.1))
  have compat (U V : T.affineOpens) (k : U.1 ≤ V.1) :
      (fun i ↦ T.presheaf.map (homOfLE k).op (a V i)) = a U := by
    apply (h U).injective
    rw [← combineAt_res p b k, ha, ha]
    exact (N.unitHomEquiv s).property ((Opens.map p.base).map (homOfLE k)).op
  choose g hg using fun i ↦ sections_glue (fun U ↦ a U i) (fun U V k ↦ congrFun (compat U V k) i)
  refine ⟨g, N.isSheaf.section_ext fun z hz ↦ ?_⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, htop⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open hz
    (⊤ : T.Opens).isOpen
  let U : T.affineOpens := ⟨V, hV⟩
  let k := (Opens.map p.base).map (homOfLE htop)
  refine ⟨p ⁻¹ᵁ V, k.le, hzV, ?_⟩
  change N.presheaf.map k.op _ = N.presheaf.map k.op _
  rw [combineAt_res p b htop]
  exact ((congrArg (combineAt p b V) (funext fun i ↦ hg i U)).trans (ha U)).trans
    ((N.unitHomEquiv s).property k.op).symm

open MathlibExt.AlgebraicGeometry.LineSectionScalars

private theorem value_scale (r : Γ(Z, ⊤)) (s : Section N) :
    value (scale r s) ⊤ = r • value s ⊤ := by
  change s.app ⊤ (value (scalarEnd Z r) ⊤) = _
  rw [show value (scalarEnd Z r) ⊤ = r from
    homSection_sectionHom (Over.mk Z.toSpecΓ) (structureModule Z) r]
  exact (congrArg (fun x : Γ(Z, ⊤) ↦ s.app ⊤ x) (mul_one r).symm).trans
    (s.app_smul r (1 : Γ(Z, ⊤)))

private lemma value_sum (a : D → Γ(T, ⊤)) :
    value (∑ i, scale (pullFunction p (a i)) (b i)) ⊤ = combineAt p b ⊤ a := by
  let ev : Section N →+ Γ(N, ⊤) :=
    { toFun := fun t ↦ value t ⊤, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change ev (∑ i, scale (pullFunction p (a i)) (b i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ value_scale _ _

private theorem exists_expansion (s : Section N)
    (h : ∀ U : T.affineOpens, Function.Bijective (combineAt p b U.1)) :
    ∃ a : D → Γ(T, ⊤), s = ∑ i, scale (pullFunction p (a i)) (b i) := by
  obtain ⟨a, ha⟩ := exists_global_expansion p b s h
  have hinj := Function.LeftInverse.injective (sectionHom_homSection (Over.mk Z.toSpecΓ) N)
  exact ⟨a, hinj (ha.symm.trans (value_sum p b a).symm)⟩

private lemma unique_expansion (h : ∀ U : T.affineOpens, Function.Injective (combineAt p b U.1))
    (a d : D → Γ(T, ⊤))
    (e : (∑ i, scale (pullFunction p (a i)) (b i)) = ∑ i, scale (pullFunction p (d i)) (b i)) :
    a = d := by
  have he := (value_sum p b a).symm.trans ((congrArg (value · ⊤) e).trans (value_sum p b d))
  funext j
  apply T.sheaf.eq_of_locally_eq' (fun U : T.affineOpens ↦ U.1) ⊤ (fun U ↦ U.1.leTop)
    (iSup_affineOpens_eq_top T).ge
  intro U
  have z := congrArg (N.presheaf.map ((Opens.map p.base).map U.1.leTop).op) he
  exact congrFun (h U (((combineAt_res p b (V := ⊤) (U := U.1) le_top a).symm.trans z).trans
    (combineAt_res p b le_top d))) j

open CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies
open MathlibExt.AlgebraicGeometry.IntegrableHiggsBundles
open MathlibExt.AlgebraicGeometry.HitchinFamilyCoefficients

section Coefficients

variable {C S : ComplexScheme} {r : ℕ} (B : CoefficientChart C r)

private def parameterMap (a : Variables B → Γ(S.left, ⊤)) : S ⟶ coefficientSpace B :=
  Over.homMk (AffineSpace.homOfVector S.hom a ≫ (AffineSpace.SpecIso _ (.of ℂ)).hom) (by
    change (AffineSpace.homOfVector S.hom a ≫ (AffineSpace.SpecIso _ (.of ℂ)).hom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Variables B) ℂ)) = S.hom
    rw [← AffineSpace.SpecIso_inv_over (n := Variables B) (.of ℂ), Category.assoc,
      Iso.hom_inv_id_assoc, AffineSpace.homOfVector_over])

private theorem parameterMap_coord (a : Variables B → Γ(S.left, ⊤)) (v : Variables B) :
    coordinate (parameterMap B a) v = a v := by
  change (AffineSpace.homOfVector S.hom a ≫ (AffineSpace.SpecIso _ (.of ℂ)).hom).appTop
    ((Scheme.ΓSpecIso _).inv (MvPolynomial.X v)) = a v
  rw [← AffineSpace.SpecIso_inv_appTop_coord (.of ℂ) v]
  change ((AffineSpace.homOfVector S.hom a ≫ (AffineSpace.SpecIso _ (.of ℂ)).hom) ≫
    (AffineSpace.SpecIso _ (.of ℂ)).inv).appTop _ = _
  simp

private def familyMapOfAffineBasis (E : CurveFamily C S (Omega C 1) r)
    (K : CharacteristicSections E) (P : PullbackPowers (prod.fst : prod C S ⟶ C).left)
    (h : ∀ (i : Fin r) (U : S.left.affineOpens), Function.Bijective
      (combineAt (prod.snd : prod C S ⟶ S).left
        (fun j ↦ pullbackSection (prod.fst : prod C S ⟶ C).left (basisSection B i j)) U.1)) :
    FamilyMap B E K P := by
  choose a ha using fun i : Fin r ↦ exists_expansion _ _
    (K.coefficient (i.val + 1) ≫ (P.comparison (i.val + 1)).inv.app (Omega C 1)) (h i)
  refine ⟨parameterMap B (fun v ↦ a v.1 v.2), fun i ↦ ?_⟩
  unfold expansion
  simp only [parameterMap_coord]
  exact ha i

open scoped TensorProduct

private theorem affine_basis [IsProper C.hom] [Flat C.hom] (i : Fin r) (U : S.left.affineOpens) :
    Function.Bijective (combineAt (prod.snd : prod C S ⟶ S).left
      (fun j ↦ pullbackSection (prod.fst : prod C S ⟶ C).left (basisSection B i j)) U.1) := by
  let M := power (Omega C 1) (i.val + 1)
  let _sc := (LineSectionBaseChange.constants S U.1).hom.toAlgebra
  have hM : IsLineBundle M := B.cotangentLine.power _
  obtain ⟨e, he⟩ := LineSectionBaseChange.affine_equiv (T := S) M hM U.1
    U.2.isCompact U.2.isQuasiSeparated
  have normalized (s : (sectionsFunctor C.hom).obj M) : e (1 ⊗ₜ[ℂ] s) =
      value (pullbackSection (LineSectionBaseChange.fst C S) (fromTop M s))
        (LineSectionBaseChange.snd C S ⁻¹ᵁ U.1) := by
    refine (he s).trans ?_
    have hh := LineSectionBaseChange.pull_section (LineSectionBaseChange.fst C S) (fromTop M s) ⊤
      (LineSectionBaseChange.snd C S ⁻¹ᵁ U.1) (by simp)
    exact (congrArg (localPullbackOn (LineSectionBaseChange.fst C S) M ⊤
      (LineSectionBaseChange.snd C S ⁻¹ᵁ U.1) (by simp))
      (homSection_sectionHom C M s).symm).trans hh
  let b := ((B.basis i).baseChange Γ(S.left, U.1)).map e
  have hb (j) : b j = value (pullbackSection (prod.fst : prod C S ⟶ C).left (basisSection B i j))
      ((prod.snd : prod C S ⟶ S).left ⁻¹ᵁ U.1) := by
    exact (congrArg e ((B.basis i).baseChange_apply Γ(S.left, U.1) j)).trans
      (normalized (B.basis i j))
  have rep (a : Fin (B.dimension i) → Γ(S.left, U.1)) : b.equivFun.symm a =
      combineAt (prod.snd : prod C S ⟶ S).left
        (fun j ↦ pullbackSection (prod.fst : prod C S ⟶ C).left (basisSection B i j)) U.1 a := by
    rw [Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (a j • ·) (hb j)
  exact (funext rep) ▸ b.equivFun.symm.bijective

/-- On a proper complex curve, equality with a prescribed expansion in degree `i` determines
every coordinate function of the map in that degree. -/
theorem MathlibExt.AlgebraicGeometry.HitchinFamilyCoefficients.coordinate_eq_of_expansion
    [IsProper C.hom] (m : S ⟶ coefficientSpace B) (i : Fin r)
    (a : Fin (B.dimension i) → Γ(S.left, ⊤))
    (h : expansion B m i = ∑ j, scale (pullFunction (prod.snd : prod C S ⟶ S).left (a j))
      (pullbackSection (prod.fst : prod C S ⟶ C).left (basisSection B i j)))
    (j : Fin (B.dimension i)) :
    coordinate m ⟨i, j⟩ = a j := by
  let p := (prod.snd : prod C S ⟶ S).left
  let b' := fun j ↦ pullbackSection (prod.fst : prod C S ⟶ C).left (basisSection B i j)
  exact congrFun (unique_expansion p b' (fun U ↦ (affine_basis B i U).1)
    (fun j ↦ coordinate m ⟨i, j⟩) a h) j

end Coefficients

/-- Construct the actual normalized coefficient map on all parameter schemes.
The native proper global-section/base-change adapter remains an explicit
proof dependency; no independently supplied Hitchin projection occurs. -/
def hitchinFamilyMap (C : ComplexScheme)
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] (r : ℕ)
    (B : CoefficientChart C r) (T : ComplexScheme)
    (E : CurveFamily C T (Omega C 1) r) (K : CharacteristicSections E)
    (P : PullbackPowers (prod.fst : prod C T ⟶ C).left) : FamilyMap B E K P := by
  have smooth : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
  have flat : Flat C.hom := inferInstance
  exact familyMapOfAffineBasis B E K P (affine_basis B)
