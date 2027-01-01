/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.QuotientUnit
public import MathlibExt.Algebra.Homology.ChainComplexAugmentation
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Zeroth homology given by a quotient

Let two nonnegative chain complexes of modules over a commutative
ring have degree-zero boundaries equal to the multiples by the
kernel of a ring surjection. A chain map inducing an isomorphism
after extension of scalars in degree zero induces an isomorphism
on zeroth homology.
-/

@[expose] public noncomputable section

namespace ChainComplex

open CategoryTheory ModuleCat

universe u

variable {A B : Type u} [CommRing A] [CommRing B]
  {K P : ChainComplex (ModuleCat.{u} A) ℕ}

/-- For nonnegative chain complexes with boundaries in degree
zero equal to the multiples by the kernel of a surjective ring
map, an isomorphism after extension of scalars in degree zero
suffices for a quasi-isomorphism in degree zero. Use
`quasiIsoAt_zero_iff_exact_and_epi_augmentation` with
`ModuleCat.surjective_ker_unit`. -/
theorem quasiIsoAt_zero_of_extendScalars (f : A →+* B) (hf : Function.Surjective f)
    (b : K ⟶ P) (hK : LinearMap.range (K.d 1 0).hom = RingHom.ker f • ⊤)
    (hP : LinearMap.range (P.d 1 0).hom = RingHom.ker f • ⊤)
    (hb : IsIso ((extendScalars f).map (b.f 0))) : QuasiIsoAt b 0 := by
  let η := (extendRestrictScalarsAdj f).unit
  have hu (M : ModuleCat.{u} A) : Function.Surjective (η.app M) ∧
      LinearMap.ker (η.app M).hom = RingHom.ker f • ⊤ := surjective_ker_unit f hf M
  have he : P.d 1 0 ≫ η.app (P.X 0) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h : LinearMap.range (P.d 1 0).hom ≤ LinearMap.ker (η.app (P.X 0)).hom :=
      le_of_eq (hP.trans (hu _).2.symm)
    exact LinearMap.mem_ker.mp (h (LinearMap.mem_range_self _ x))
  let a := (toSingle₀Equiv P _).symm ⟨η.app (P.X 0), he⟩
  have ha : a.f 0 = η.app (P.X 0) := toSingle₀Equiv_symm_apply_f_zero _ _
  have : QuasiIsoAt a 0 := by
    rw [quasiIsoAt_zero_iff_exact_and_epi_augmentation, ModuleCat.epi_iff_surjective,
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (P.d 1 0).hom = LinearMap.ker (a.f 0).hom ∧ Function.Surjective (a.f 0)
    rw [ha]
    exact ⟨hP.trans (hu _).2.symm, (hu _).1⟩
  rw [← quasiIsoAt_iff_comp_right _ a, quasiIsoAt_zero_iff_exact_and_epi_augmentation,
    ModuleCat.epi_iff_surjective, ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change LinearMap.range (K.d 1 0).hom = LinearMap.ker (b.f 0 ≫ a.f 0).hom ∧
    Function.Surjective (b.f 0 ≫ a.f 0)
  erw [ha, η.naturality (b.f 0), hK]
  have h := surjective_ker_comp_iso (η.app (K.X 0))
    ((restrictScalars f).map ((extendScalars f).map (b.f 0))) _ (hu _)
  exact ⟨h.2.symm, h.1⟩

end ChainComplex
