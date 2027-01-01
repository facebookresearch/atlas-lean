/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Multiplicity

/-!
# The affine multiplicity is the length of the stalk

On an affine neighbourhood the germ map of a quasi-coherent sheaf is a localization:
clear a power of a basic open denominator to represent a germ, and use the same basic
open criterion to detect equality of germs. Base change to the local ring therefore
identifies the tensor product in `mult` with the stalk of the sheaf.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology.Internal

universe u

variable {X : Scheme.{u}} {V : X.Opens} {F : X.Modules}

-- A germ is represented by an affine section after multiplying by a local unit.
private lemma clear_germ (hF : IsQC F) (hV : IsAffineOpen V) (x : V)
    (t : F.presheaf.stalk x.val) :
    ∃ (s : Γ(F, V)) (a : Γ(X, V)), a ∉ (hV.primeIdealOf x).asIdeal ∧
      X.presheaf.germ V x.val x.property a • t = F.presheaf.germ V x.val x.property s := by
  obtain ⟨W, _, hw, b, rfl⟩ := F.presheaf.exists_le_germ_eq t x.property
  obtain ⟨a, ia, ha⟩ := hV.exists_basicOpen_le (⟨x.val, hw⟩ : W) x.property
  obtain ⟨n, s, hs⟩ := hF.ext' hV a (rs F ia b)
  have hu : a ∈ (hV.primeIdealOf x).asIdeal.primeCompl :=
    (hV.mem_basicOpen_iff_notMem_primeIdealOf x a).mp ha
  refine ⟨s, a ^ n, pow_mem hu n, ?_⟩
  have he := congrArg (F.presheaf.germ (X.basicOpen a) x.val ha) hs
  rw [← ro_pow, Scheme.Modules.germ_smul] at he
  exact (by
    unfold ro rs at he
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply] at he
    exact he.symm)

-- A section with zero germ is killed by a scalar outside the corresponding prime.
private lemma kill_section (hF : IsQC F) (hV : IsAffineOpen V) (x : V) (s : Γ(F, V))
    (hs : F.presheaf.germ V x.val x.property s = 0) :
    ∃ a : (hV.primeIdealOf x).asIdeal.primeCompl, a.val • s = 0 := by
  obtain ⟨W, hw, i, j, h⟩ := F.presheaf.germ_eq x.val x.property x.property s 0
    (by rw [hs, map_zero])
  obtain ⟨a, ia, ha⟩ := hV.exists_basicOpen_le (⟨x.val, hw⟩ : W) x.property
  have hu : a ∈ (hV.primeIdealOf x).asIdeal.primeCompl :=
    (hV.mem_basicOpen_iff_notMem_primeIdealOf x a).mp ha
  have e : rs F (leOfHom i) s = 0 := h.trans (map_zero _)
  obtain ⟨n, hn⟩ := hF.tors' hV a s ((rs_rs F (leOfHom i) ia s).symm.trans
    ((congrArg (rs F ia) e).trans (rs_zero _ _)))
  exact ⟨⟨a ^ n, pow_mem hu n⟩, hn⟩

-- The length computed by localization of sections agrees with the intrinsic stalk length.
theorem mult_eq_length_stalk (hF : IsQC F) (hV : IsAffineOpen V) (x : V) :
    mult x F = Module.length (X.presheaf.stalk x.val) (F.presheaf.stalk x.val) := by
  let A := X.presheaf.stalk x.val
  let M := F.presheaf.stalk x.val
  let S := (hV.primeIdealOf x).asIdeal.primeCompl
  let : Algebra Γ(X, V) A := X.presheaf.algebra_section_stalk x
  have : IsLocalization S A := hV.isLocalization_stalk x
  let : Module Γ(X, V) M := Module.compHom M (algebraMap Γ(X, V) A)
  have : IsScalarTower Γ(X, V) A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let g : Γ(F, V) →ₗ[Γ(X, V)] M :=
    { toFun := F.presheaf.germ V x.val x.property
      map_add' := map_add _
      map_smul' := Scheme.Modules.germ_smul F x.val V x.property }
  have hg : IsLocalizedModule S g := by
    refine ⟨fun a ↦ (Module.End.isUnit_iff _).mpr ?_, fun t ↦ ?_, fun {s t} h ↦ ?_⟩
    · exact (IsLocalization.map_units A a).smul_bijective (β := M)
    · obtain ⟨s, a, ha, he⟩ := clear_germ hF hV x t
      exact ⟨⟨s, ⟨a, ha⟩⟩, he⟩
    · obtain ⟨a, ha⟩ := kill_section hF hV x (s - t) (show g (s - t) = 0 from by
        rw [map_sub, h, sub_self])
      rw [smul_sub] at ha
      exact ⟨a, sub_eq_zero.mp ha⟩
  exact ((isLocalizedModule_iff_isBaseChange S A g).mp hg).equiv.length_eq

end MathlibExt.AlgebraicGeometry.ModulesCohomology.Internal
