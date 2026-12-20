/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairCoefficientMaps
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Quasi-isomorphisms of coefficient disk pairs

The transported deformation makes every homology degree other than one zero. Consequently
a chain map between coefficient exterior disk pairs is a quasi-isomorphism exactly when its
degree-one homology map is an isomorphism. For maps induced by the two endpoints, this is
the condition that the coefficient tensor map be an isomorphism.

\(F(E(a,b))\text{ is a quasi-isomorphism}\iff F(a\otimes b)\text{ is an isomorphism}\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM uD vD

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex

variable (R : Type uR) [CommRing R] (M N : ModuleCat.{uM} R)
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [Abelian D]
variable (F : ModuleCat.{max uR uM} R ⥤ D) [F.Additive]

local notation "C" => exteriorDiskPairCoefficientComplex R M N F

private theorem coefficientHomology_isZero_of_id_eq_zero (n : ℕ)
    (h : 𝟙 (C.homology n) = 0) : IsZero (C.homology n) where
  unique_to Y := ⟨⟨⟨0⟩, fun f => by
    calc
      f = 𝟙 (C.homology n) ≫ f := (Category.id_comp f).symm
      _ = 0 := by rw [h, zero_comp]⟩⟩
  unique_from Y := ⟨⟨⟨0⟩, fun f => by
    calc
      f = f ≫ 𝟙 (C.homology n) := (Category.comp_id f).symm
      _ = 0 := by rw [h, comp_zero]⟩⟩

/-- Away from degree one the homology map of the coefficient mixed projector is zero.

\(H_n(Q_F)=0\) for \(n\ne1\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientProjector_homology_of_ne (n : ℕ) (hn : n ≠ 1) :
    HomologicalComplex.homologyMap (exteriorDiskPairCoefficientProjector R M N F) n = 0 := by
  apply (cancel_epi (C.homologyπ n)).1
  apply (cancel_mono (C.homologyι n)).1
  simp only [HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.homologyπ_naturality_assoc, Category.assoc,
    HomologicalComplex.homology_π_ι, HomologicalComplex.homology_π_ι_assoc,
    HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i_assoc,
    exteriorDiskPairCoefficientProjector_f_of_ne R M N F n hn, comp_zero, zero_comp]

/-- The coefficient disk pair has zero homology in every degree other than one.

\(H_n(F(E(K)))=0\) for \(n\ne1\).

Source: derived here. -/
theorem exteriorDiskPairCoefficient_isZero_homology_of_ne (n : ℕ) (hn : n ≠ 1) :
    IsZero (C.homology n) := by
  have h := (exteriorDiskPairCoefficientDeformation R M N F).homologyMap_eq n
  rw [HomologicalComplex.homologyMap_id,
    exteriorDiskPairCoefficientProjector_homology_of_ne R M N F n hn] at h
  exact coefficientHomology_isZero_of_id_eq_zero R M N F n h

/-- For any chain map between coefficient disk pairs, quasi-isomorphism is determined by
its degree-one homology map.

\(f\text{ is a quasi-isomorphism}\iff H_1(f)\text{ is an isomorphism}\).

Source: derived here. -/
theorem exteriorDiskPairCoefficient_quasiIso_iff_homology_one
    {M' N' : ModuleCat.{uM} R} {G : ModuleCat.{max uR uM} R ⥤ D} [G.Additive]
    (f : C ⟶ exteriorDiskPairCoefficientComplex R M' N' G) :
    HomologicalComplex.QuasiIso f ↔ IsIso (HomologicalComplex.homologyMap f 1) := by
  constructor
  · intro h
    letI := h
    exact (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap f 1).mp (inferInstance)
  · intro h
    refine ⟨fun n => ?_⟩
    apply (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap f n).mpr
    by_cases hn : n = 1
    · subst n
      exact h
    · exact (exteriorDiskPairCoefficient_isZero_homology_of_ne R M N F n hn).isIso
        (exteriorDiskPairCoefficient_isZero_homology_of_ne R M' N' G n hn)
        (HomologicalComplex.homologyMap f n)

variable {M N}
variable {M' N' : ModuleCat.{uM} R} (a : M ⟶ M') (b : N ⟶ N')

/-- The induced first-homology map is invertible exactly when the coefficient tensor map is.

\(H_1(F(E(a,b)))\text{ is invertible}\iff F(a\otimes b)\text{ is invertible}\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientMap_homology_isIso_iff :
    IsIso (HomologicalComplex.homologyMap (exteriorDiskPairCoefficientMap R a b F) 1) ↔
      IsIso (F.map (diskPairMixedModuleMap R a b)) := by
  let e := exteriorDiskPairCoefficientHomologyIso R M N F
  let e' := exteriorDiskPairCoefficientHomologyIso R M' N' F
  have hn := exteriorDiskPairCoefficientHomologyReadout_map R a b F
  change HomologicalComplex.homologyMap (exteriorDiskPairCoefficientMap R a b F) 1 ≫ e'.hom =
    e.hom ≫ F.map (diskPairMixedModuleMap R a b) at hn
  have ht : F.map (diskPairMixedModuleMap R a b) =
      e.inv ≫ HomologicalComplex.homologyMap (exteriorDiskPairCoefficientMap R a b F) 1 ≫
        e'.hom := by
    calc
      _ = e.inv ≫ (e.hom ≫ F.map (diskPairMixedModuleMap R a b)) := by
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = _ := by rw [← hn]; simp only [Category.assoc]
  constructor
  · intro h
    letI := h
    rw [ht]
    infer_instance
  · intro h
    letI := h
    rw [exteriorDiskPairCoefficientHomologyMap_eq]
    infer_instance

/-- A pair-induced coefficient chain map is a quasi-isomorphism precisely when its
coefficient tensor map is invertible.

\(F(E(a,b))\text{ is a quasi-isomorphism}\iff F(a\otimes b)\text{ is invertible}\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientMap_quasiIso_iff :
    HomologicalComplex.QuasiIso (exteriorDiskPairCoefficientMap R a b F) ↔
      IsIso (F.map (diskPairMixedModuleMap R a b)) :=
  (exteriorDiskPairCoefficient_quasiIso_iff_homology_one R M N F _).trans
    (exteriorDiskPairCoefficientMap_homology_isIso_iff (R := R) (F := F) (a := a) (b := b))

end exteriorPower
