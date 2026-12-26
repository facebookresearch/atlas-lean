/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ShortComplex.CokernelCompFunctor
import MathlibExt.Algebra.Homology.ProjectiveImageQuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Ring
meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero cokernel composition and a projective-image contraction

The integer matrix pair is multiplication by 2 followed by multiplication by 3 on ℤ².
Its cokernel short complex has nonzero first-map image detected by (3,0) in (ℤ/6)².
Swap and shear comparisons have different composite values (1,1) and (0,1), so the order
of the actual functor maps is observable. Exactness is earned from the cokernel
projections and their universal exact sequence.

Over ℚ, the cone of the identity of a degree-zero stalk is a nonzero contractible complex.
Its map to zero is quasi-isomorphic and is not an isomorphism in degree zero. The original
projective-image API supplies a contraction whose degree-minus-one coordinate is -1.
Both module categories have object universe 1 and morphism universe 0.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open scoped ZeroObject

noncomputable section

namespace MathlibExtTest.CokernelCompositionResearcher

namespace IntegerCokernels

private abbrev C := ModuleCat.{0} ℤ
private abbrev V : C := ModuleCat.of ℤ (ℤ × ℤ)
private abbrev R6 : C := ModuleCat.of ℤ (ZMod 6 × ZMod 6)

private def scalar (r : ℤ) : V ⟶ V :=
  ModuleCat.ofHom (r • (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)))

private def swap : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (x.2, x.1)
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

private def shear : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (x.1 + x.2, x.2)
    map_add' := by intro x y; ext <;> simp <;> ring
    map_smul' := by intro r x; ext <;> simp [smul_eq_mul, mul_add] }

private abbrev S : ComposableArrows C 2 := ComposableArrows.mk₂ (scalar 2) (scalar 3)
private abbrev F := ShortComplex.cokernelCompFunctor (C := C)
private abbrev Q := F.obj S

private abbrev π1 : V ⟶ Q.X₁ := cokernel.π (S.map' 0 1)
private abbrev π2 : V ⟶ Q.X₂ := cokernel.π (S.map' 0 2)
private abbrev π3 : V ⟶ Q.X₃ := cokernel.π (S.map' 1 2)

private def residue6 : V ⟶ R6 := ModuleCat.ofHom
  { toFun := fun x => ((x.1 : ZMod 6), (x.2 : ZMod 6))
    map_add' := by intro x y; ext <;> simp
    map_smul' := by intro r x; ext <;> simp [smul_eq_mul, zsmul_eq_mul] }

private lemma residue6_kills : S.map' 0 2 ≫ residue6 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (((3 * (2 * x.1) : ℤ) : ZMod 6),
    ((3 * (2 * x.2) : ℤ) : ZMod 6)) = (0, 0)
  have hzero : (3 : ZMod 6) * 2 = 0 := by decide
  have hmul (z : ℤ) : ((3 * (2 * z) : ℤ) : ZMod 6) = 0 := by
    calc
      _ = ((3 : ZMod 6) * 2) * (z : ZMod 6) := by
        norm_num only [Int.cast_mul] <;> ring
      _ = 0 := by rw [hzero, zero_mul]
  ext <;> exact hmul _

private def detect6 : Q.X₂ ⟶ R6 :=
  cokernel.desc (S.map' 0 2) residue6 residue6_kills

private lemma π2_detect : π2 ≫ detect6 = residue6 :=
  cokernel.π_desc _ _ _

private lemma first_coordinate (x : V) :
    Q.f.hom (π1.hom x) = π2.hom ((scalar 3).hom x) :=
  ConcreteCategory.congr_hom (ShortComplex.cokernelCompFunctor_obj_f S) x

private lemma second_coordinate (x : V) : Q.g.hom (π2.hom x) = π3.hom x :=
  ConcreteCategory.congr_hom (ShortComplex.cokernelCompFunctor_obj_g S) x

private lemma detect_class (x : V) : detect6.hom (π2.hom x) = residue6.hom x :=
  ConcreteCategory.congr_hom π2_detect x

private def sourceClass : Q.X₁ := π1.hom (1, 0)
private def middleClass : Q.X₂ := π2.hom (1, 0)
private def imageClass : Q.X₂ := Q.f.hom sourceClass

example : detect6.hom middleClass = ((1, 0) : ZMod 6 × ZMod 6) := by
  exact (detect_class (1, 0)).trans (by norm_num [residue6])

example : detect6.hom imageClass = ((3, 0) : ZMod 6 × ZMod 6) := by
  change detect6.hom (Q.f.hom (π1.hom (1, 0))) = _
  rw [first_coordinate]
  change detect6.hom (π2.hom (3, 0)) = _
  exact (detect_class (3, 0)).trans (by norm_num [residue6])

example : imageClass ≠ 0 := by
  intro hz
  have hv : detect6.hom imageClass = ((3, 0) : ZMod 6 × ZMod 6) := by
    change detect6.hom (Q.f.hom (π1.hom (1, 0))) = _
    rw [first_coordinate]
    exact (detect_class (3, 0)).trans (by norm_num [residue6, scalar])
  rw [hz, map_zero] at hv
  have hc := congrArg Prod.fst hv
  norm_num at hc
  exact (by decide : (0 : ZMod 6) ≠ 3) hc

example : Q.g.hom imageClass = 0 :=
  Q.zero_apply sourceClass

private lemma actual_exact : Q.Exact := by
  apply (ShortComplex.moduleCat_exact_iff Q).2
  intro z hz
  letI instMiddleCokernelProjectionEpi : Epi π2 :=
    inferInstanceAs (Epi (cokernel.π (S.map' 0 2)))
  obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective π2).1 inferInstance z
  have hk : π3.hom v = 0 := by
    rw [← second_coordinate, hv]
    exact hz
  let E : ShortComplex C :=
    ShortComplex.mk (S.map' 1 2) π3 (cokernel.condition (S.map' 1 2))
  have he : E.Exact := ShortComplex.exact_cokernel (S.map' 1 2)
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff E).1 he v hk
  refine ⟨π1.hom w, ?_⟩
  exact (first_coordinate w).trans ((congrArg π2.hom hw).trans hv)

example : LinearMap.range Q.f.hom = LinearMap.ker Q.g.hom :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker Q).1 actual_exact

private lemma scalar_commutes (r : ℤ) (m : V ⟶ V) : scalar r ≫ m = m ≫ scalar r := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change m.hom (r • x) = r • m.hom x
  exact m.hom.map_smul r x

private def comparison (m : V ⟶ V) : S ⟶ S :=
  ComposableArrows.homMk₂ m m m (scalar_commutes 2 m) (scalar_commutes 3 m)

private lemma middle_comparison (m : V ⟶ V) :
    π2 ≫ (F.map (comparison m)).τ₂ = m ≫ π2 := by
  change cokernel.π (S.map' 0 2) ≫
    cokernel.map (S.map' 0 2) (S.map' 0 2)
      (ComposableArrows.app' (comparison m) 0)
      (ComposableArrows.app' (comparison m) 2)
      (ComposableArrows.naturality' (comparison m) 0 2).symm = _
  rw [cokernel.π_desc]
  rfl

private lemma comparison_value (m : V ⟶ V) (x : V) :
    ((F.map (comparison m)).τ₂).hom (π2.hom x) = π2.hom (m.hom x) :=
  ConcreteCategory.congr_hom (middle_comparison m) x

example : detect6.hom (((F.map (comparison swap)).τ₂).hom middleClass) =
    ((0, 1) : ZMod 6 × ZMod 6) := by
  rw [show middleClass = π2.hom (1, 0) from rfl, comparison_value]
  exact (detect_class (0, 1)).trans (by norm_num [residue6])

example : detect6.hom
    (((F.map (comparison swap) ≫ F.map (comparison shear)).τ₂).hom middleClass) =
      ((1, 1) : ZMod 6 × ZMod 6) := by
  change detect6.hom (((F.map (comparison shear)).τ₂).hom
    (((F.map (comparison swap)).τ₂).hom (π2.hom (1, 0)))) = _
  rw [comparison_value, comparison_value]
  exact (detect_class (1, 1)).trans (by norm_num [residue6])

example : detect6.hom
    (((F.map (comparison shear) ≫ F.map (comparison swap)).τ₂).hom middleClass) =
      ((0, 1) : ZMod 6 × ZMod 6) := by
  change detect6.hom (((F.map (comparison swap)).τ₂).hom
    (((F.map (comparison shear)).τ₂).hom (π2.hom (1, 0)))) = _
  rw [comparison_value, comparison_value]
  exact (detect_class (0, 1)).trans (by norm_num [residue6])

example : F.map (comparison swap) ≫ F.map (comparison shear) ≠
    F.map (comparison shear) ≫ F.map (comparison swap) := by
  intro h
  have hv := congrArg (fun t : Q ⟶ Q => detect6.hom (t.τ₂.hom middleClass)) h
  change detect6.hom (((F.map (comparison shear)).τ₂).hom
    (((F.map (comparison swap)).τ₂).hom (π2.hom (1, 0)))) =
      detect6.hom (((F.map (comparison swap)).τ₂).hom
        (((F.map (comparison shear)).τ₂).hom (π2.hom (1, 0)))) at hv
  rw [comparison_value, comparison_value, comparison_value, comparison_value,
    detect_class, detect_class] at hv
  have hc := congrArg Prod.fst hv
  norm_num [residue6, swap, shear] at hc
  exact (by decide : (1 : ZMod 6) ≠ 0) hc

example : detect6.hom
    (((F.map (comparison swap ≫ comparison shear)).τ₂).hom middleClass) =
      ((1, 1) : ZMod 6 × ZMod 6) := by
  rw [F.map_comp]
  change detect6.hom (((F.map (comparison shear)).τ₂).hom
    (((F.map (comparison swap)).τ₂).hom (π2.hom (1, 0)))) = _
  rw [comparison_value, comparison_value]
  exact (detect_class (1, 1)).trans (by norm_num [residue6])

end IntegerCokernels

namespace ProjectiveCone

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev stalk : CochainComplex C ℤ :=
  (HomologicalComplex.single C (.up ℤ) 0).obj Q
private abbrev cone : CochainComplex C ℤ := CochainComplex.mappingCone (𝟙 stalk)
private abbrev zeroComplex : CochainComplex C ℤ := 0
private abbrev collapse : cone ⟶ zeroComplex := 0

private instance instStalkLE : stalk.IsStrictlyLE 0 := by
  apply (stalk.isStrictlyLE_iff 0).2
  intro n hn
  exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Q n (ne_of_gt hn)

private instance instConeLE : cone.IsStrictlyLE 0 := by
  apply (cone.isStrictlyLE_iff 0).2
  intro n hn
  change IsZero (homotopyCofiber.X (𝟙 stalk) n)
  apply homotopyCofiber.isZero_X (𝟙 stalk) n (stalk.isZero_of_isStrictlyLE 0 n hn)
  intro m hm
  change n + 1 = m at hm
  exact stalk.isZero_of_isStrictlyLE 0 m (by omega)

private instance instZeroLE : zeroComplex.IsStrictlyLE 0 := by
  apply (zeroComplex.isStrictlyLE_iff 0).2
  intro n hn
  exact (HomologicalComplex.eval C (.up ℤ) n).map_isZero
    (isZero_zero (CochainComplex C ℤ))

private def nativeEquivalence : HomotopyEquiv cone zeroComplex where
  hom := collapse
  inv := 0
  homotopyHomInvId := by
    simpa only [collapse, zero_comp] using
      (CochainComplex.mappingCone.homotopyToZeroOfId stalk).symm
  homotopyInvHomId := Homotopy.ofEq (by ext n; simp)

private lemma mapped_collapse_quasiIso :
    QuasiIso (((𝟭 C).mapHomologicalComplex (.up ℤ)).map collapse) :=
  ((𝟭 C).mapHomotopyEquiv nativeEquivalence).quasiIso_hom

private lemma cone_term_projective (n : ℤ) : Projective ((𝟭 C).obj (cone.X n)) := by
  infer_instance

private lemma zero_term_projective (n : ℤ) :
    Projective ((𝟭 C).obj (zeroComplex.X n)) := by
  infer_instance

private def recovered : HomotopyEquiv cone zeroComplex :=
  (𝟭 C).projectiveImageHomotopyEquiv cone zeroComplex 0 0
    cone_term_projective zero_term_projective collapse mapped_collapse_quasiIso

private def recoveredHomotopy : Homotopy (collapse ≫ recovered.inv) (𝟙 cone) :=
  (𝟭 C).projectiveImageHomInvHomotopy cone zeroComplex 0 0
    cone_term_projective zero_term_projective collapse mapped_collapse_quasiIso

private def unitVector : cone.X 0 :=
  ((CochainComplex.mappingCone.inr (𝟙 stalk)).f 0).hom (1 : ℚ)

private def detector0 : cone.X 0 ⟶ Q :=
  (CochainComplex.mappingCone.snd (𝟙 stalk)).v 0 0 rfl

private def detectorNeg : cone.X (-1) ⟶ Q :=
  (CochainComplex.mappingCone.fst (𝟙 stalk)).1.v (-1) 0 rfl

private lemma detector0_unit : detector0.hom unitVector = 1 :=
  ConcreteCategory.congr_hom
    (CochainComplex.mappingCone.inr_f_snd_v (𝟙 stalk) 0) (1 : ℚ)

example : unitVector ≠ 0 := by
  intro hz
  have h := detector0_unit
  rw [hz, map_zero] at h
  exact zero_ne_one h

example : ¬ IsIso (collapse.f 0) := by
  intro hiso
  letI instCollapseComponentIso : IsIso (collapse.f 0) := hiso
  have hi := (ModuleCat.mono_iff_injective (collapse.f 0)).1 inferInstance
  have hv : unitVector = 0 := hi (by simp [collapse])
  have hc := detector0_unit
  rw [hv, map_zero] at hc
  exact zero_ne_one hc

example : detectorNeg.hom ((recoveredHomotopy.hom 0 (-1)).hom unitVector) = -1 := by
  have hzero : cone.d 0 1 = 0 :=
    (cone.isZero_of_isStrictlyLE 0 1 (by omega)).eq_of_tgt _ _
  have hc := recoveredHomotopy.comm (0 : ℤ)
  rw [dNext_eq _ (by simp : (ComplexShape.up ℤ).Rel 0 1),
    prevD_eq _ (by simp : (ComplexShape.up ℤ).Rel (-1) 0)] at hc
  simp only [collapse, zero_comp, HomologicalComplex.zero_f_apply,
    HomologicalComplex.id_f, hzero, zero_add] at hc
  have hd : cone.d (-1) 0 ≫ detector0 = detectorNeg := by
    have h := CochainComplex.mappingCone.d_snd_v (𝟙 stalk) (-1) 0 rfl
    dsimp only [cone, detector0, detectorNeg, stalk, HomologicalComplex.single] at h ⊢
    simp only [HomologicalComplex.id_f, HomologicalComplex.single_obj_d,
      Category.comp_id, comp_zero] at h
    have ht : cone.d (-1) 0 ≫ detector0 =
        detectorNeg + (0 : cone.X (-1) ⟶ Q) := by
      exact h
    exact ht.trans (add_zero detectorNeg)
  have he := congrArg (fun f : cone.X 0 ⟶ cone.X 0 => f ≫ detector0) hc
  rw [Preadditive.add_comp, Category.assoc, hd, Category.id_comp, zero_comp] at he
  have hv := ConcreteCategory.congr_hom he unitVector
  change (0 : ℚ) =
    detectorNeg.hom ((recoveredHomotopy.hom 0 (-1)).hom unitVector) +
      detector0.hom unitVector at hv
  rw [detector0_unit] at hv
  calc
    _ = (detectorNeg.hom ((recoveredHomotopy.hom 0 (-1)).hom unitVector) + 1) - 1 := by
      ring
    _ = 0 - 1 := congrArg (fun r : ℚ => r - 1) hv.symm
    _ = -1 := by norm_num

end ProjectiveCone

end MathlibExtTest.CokernelCompositionResearcher
