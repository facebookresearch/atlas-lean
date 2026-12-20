/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExtTest.Algebra.Homology.ExteriorDiskPairAdditiveControls
public import Lean.Elab.Tactic.Omega

/-!
# Characteristic-three and two-stage coefficient controls

Tensoring with `ZMod 3` makes the scalar chain map `(2,1)` a quasi-isomorphism while its
coefficient complex still has nonzero first homology. The same functor sends an injective
integer multiplication-by-three map to a nonmonic zero map. Applying it after tensoring
with `ZMod 2` kills the nonzero first-stage class and contracts the whole coefficient complex.

\(H_1(F_3(E))\ne0,\quad F_3(E(2,1))\text{ is a quasi-isomorphism},
  \quad F_3F_2(E)\simeq0\).

Source: derived here.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.ExteriorDiskPairTwoStageCoefficients

open CategoryTheory Limits MonoidalCategory HomologicalComplex exteriorPower
open MathlibExtTest.ExteriorDiskPairAdditiveControls
open scoped TensorProduct

/-- The second coefficient functor tensors on the left with the three-element residue module.

\(F_3(X)=\mathbb Z/3\otimes_{\mathbb Z}X\).

Source: derived here. -/
abbrev F3 : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  MonoidalCategory.tensorLeft (ModuleCat.of ℤ (ZMod 3))

/-- The ordered two-stage functor applies the two-element coefficients first.

\(F_{32}=F_3\circ F_2\).

Source: derived here. -/
abbrev F32 : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := F2 ⋙ F3

private theorem residueThree_smul (a : ZMod 3) : (3 : ℤ) • a = 0 := by
  calc
    _ = a + a + a := by
      rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    _ = (3 : ZMod 3) * a := by
      rw [show (3 : ZMod 3) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
    _ = 0 := by norm_num

/-- Every tensor with the three-element residue module is annihilated by three.

\(3x=0\) for \(x\in F_3(X)\).

Source: derived here. -/
theorem tensorThree_exponent (X : ModuleCat.{0} ℤ) (x : ZMod 3 ⊗[ℤ] X) :
    (3 : ℤ) • x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a m => rw [TensorProduct.smul_tmul', residueThree_smul, TensorProduct.zero_tmul]
  | add x y hx hy => rw [smul_add, hx, hy, zero_add]

private theorem tensorThree_double_double (x : F3.obj A) : (x + x) + (x + x) = x := by
  calc
    _ = (3 : ℤ) • x + x := by
      rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      simp only [add_assoc]
    _ = x := by rw [tensorThree_exponent A x, zero_add]

/-- Doubling on the coefficient integer object is an explicitly self-inverse isomorphism.

\(2(2x)=x\) on \(F_3(\mathbb Z)\).

Source: derived here. -/
def tensorThreeDoublingIso : F3.obj A ≅ F3.obj A where
  hom := 𝟙 (F3.obj A) + 𝟙 (F3.obj A)
  inv := 𝟙 (F3.obj A) + 𝟙 (F3.obj A)
  hom_inv_id := by ext x; exact tensorThree_double_double x
  inv_hom_id := by ext x; exact tensorThree_double_double x

/-- The scalar chain map `(2,1)` becomes a quasi-isomorphism after three-element coefficients.

\(F_3(E(2,1))\text{ is a quasi-isomorphism}\).

Source: derived here. -/
theorem tensorThree_scalar_quasiIso :
    HomologicalComplex.QuasiIso (exteriorDiskPairCoefficientScalarMap ℤ F3 2 1) := by
  apply (exteriorDiskPairCoefficientScalar_two_quasiIso_iff ℤ F3).mpr
  change IsIso tensorThreeDoublingIso.hom
  infer_instance

/-- Without a coefficient change, the scalar chain map `(2,1)` is not a quasi-isomorphism.

\(E(2,1)\text{ is not a quasi-isomorphism over }\mathbb Z\).

Source: derived here. -/
theorem integer_scalar_not_quasiIso :
    ¬HomologicalComplex.QuasiIso
      (exteriorDiskPairCoefficientScalarMap ℤ (𝟭 (ModuleCat.{0} ℤ)) 2 1) := by
  intro h
  have hi := (exteriorDiskPairCoefficientScalar_two_quasiIso_iff
    ℤ (𝟭 (ModuleCat.{0} ℤ))).mp h
  letI := hi
  have hs := (ModuleCat.epi_iff_surjective (𝟙 A + 𝟙 A)).mp (inferInstance)
  obtain ⟨n, hn⟩ := hs 1
  change n + n = 1 at hn
  omega

/-- The unit tensor for the three-element coefficient object is nonzero.

\(1\otimes1\ne0\in F_3(\mathbb Z)\).

Source: derived here. -/
theorem tensorThree_unit_ne_zero : ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ)) ≠ 0 := by
  intro h
  have hu := congrArg (TensorProduct.rid ℤ (ZMod 3)) h
  norm_num at hu

/-- The three-element coefficient homology class is defined by the computed inverse coordinate.

\(g_3=\Phi_{F_3}^{-1}(1\otimes1)\).

Source: derived here. -/
def modThreeClass :=
  (exteriorDiskPairCoefficientScalarIso ℤ F3).inv ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ))

/-- The computed coordinate of the three-element homology class is the unit tensor.

\(\Phi_{F_3}(g_3)=1\otimes1\).

Source: derived here. -/
theorem modThreeClass_coordinate :
    (exteriorDiskPairCoefficientScalarIso ℤ F3).hom modThreeClass =
      (1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ) :=
  congrArg (fun f => f ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ)))
    (exteriorDiskPairCoefficientScalarIso ℤ F3).inv_hom_id

/-- The three-element coefficient complex has a nonzero first-homology class.

\(g_3\ne0\).

Source: derived here. -/
theorem modThreeClass_ne_zero : modThreeClass ≠ 0 := by
  intro h
  apply tensorThree_unit_ne_zero
  simpa only [modThreeClass_coordinate, map_zero] using
    congrArg (exteriorDiskPairCoefficientScalarIso ℤ F3).hom h

/-- The three-element coefficient complex is not contractible.

\(F_3(E)\not\simeq0\).

Source: derived here. -/
theorem tensorThree_not_contractible :
    ¬Nonempty (Homotopy (𝟙 (exteriorDiskPairCoefficientComplex ℤ A A F3)) 0) := by
  rintro ⟨h⟩
  have hh := h.homologyMap_eq 1
  rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at hh
  apply modThreeClass_ne_zero
  exact congrArg (fun f => f modThreeClass) hh

/-- Integer multiplication by three is monic before applying the coefficient functor.

\(m_3:\mathbb Z\to\mathbb Z\text{ is monic}\).

Source: derived here. -/
theorem integer_three_mono :
    Mono (ModuleCat.ofHom ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) : A ⟶ A) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  change 3 * x = 3 * y at h
  omega

/-- Tensoring the integer multiplication-by-three map gives zero.

\(F_3(m_3)=0\).

Source: derived here. -/
theorem tensorThree_three_zero :
    F3.map (ModuleCat.ofHom ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) : A ⟶ A) = 0 := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul a n =>
    change (TensorProduct.map (LinearMap.id : ZMod 3 →ₗ[ℤ] ZMod 3)
      ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) (a ⊗ₜ[ℤ] n) = 0
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change a ⊗ₜ[ℤ] ((3 : ℤ) • n) = 0
    rw [TensorProduct.tmul_smul]
    exact tensorThree_exponent A (a ⊗ₜ[ℤ] n)
  | add x y hx hy => rw [map_add, hx, hy, zero_add]

/-- The image of a proved monic integer map is not monic after three-element coefficients.

\(F_3(m_3)\text{ is not monic}\).

Source: derived here. -/
theorem tensorThree_three_not_mono :
    ¬Mono (F3.map (ModuleCat.ofHom ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) : A ⟶ A)) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).mp h
  apply tensorThree_unit_ne_zero
  apply hi
  rw [tensorThree_three_zero]
  rfl

/-- The ordered two-stage tensors are also annihilated by two through their inner factor.

\(2x=0\) for \(x\in F_3F_2(X)\).

Source: derived here. -/
theorem tensorThirtyTwo_two (X : ModuleCat.{0} ℤ)
    (x : ZMod 3 ⊗[ℤ] (ZMod 2 ⊗[ℤ] X)) : (2 : ℤ) • x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    rw [← TensorProduct.tmul_smul, tensorTwo_exponent X y, TensorProduct.tmul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, zero_add]

/-- The ordered two-stage tensor is zero because its two coprime scalar annihilators differ
by one.

\(x=3x-2x=0\) in \(F_3F_2(X)\).

Source: derived here. -/
theorem tensorThirtyTwo_zero (X : ModuleCat.{0} ℤ)
    (x : ZMod 3 ⊗[ℤ] (ZMod 2 ⊗[ℤ] X)) : x = 0 := by
  calc
    x = (3 : ℤ) • x - (2 : ℤ) • x := by rw [← sub_smul]; norm_num
    _ = 0 := by rw [tensorThree_exponent (F2.obj X) x, tensorThirtyTwo_two X x, sub_self]

/-- Each object of the two-stage coefficient functor is a zero object, proved from its tensors.

\(F_3F_2(X)=0\).

Source: derived here. -/
theorem tensorThirtyTwo_obj_isZero (X : ModuleCat.{0} ℤ) : IsZero (F32.obj X) := by
  letI : Subsingleton (F32.obj X) :=
    ⟨fun x y => (tensorThirtyTwo_zero X x).trans (tensorThirtyTwo_zero X y).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- The identity of the two-stage coefficient exterior complex is zero in every degree.

\(\mathrm{id}_{F_3F_2(E)}=0\).

Source: derived here. -/
theorem tensorThirtyTwo_identity_zero :
    𝟙 (exteriorDiskPairCoefficientComplex ℤ A A F32) = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  change 𝟙 (F32.obj ((exteriorDiskPair ℤ A A).X i)) = 0
  exact (tensorThirtyTwo_obj_isZero ((exteriorDiskPair ℤ A A).X i)).eq_of_src _ _

/-- The two-stage coefficient exterior complex has an explicit contraction.

\(F_3F_2(E)\simeq0\).

Source: derived here. -/
def tensorThirtyTwoContraction :
    Homotopy (𝟙 (exteriorDiskPairCoefficientComplex ℤ A A F32)) 0 :=
  Homotopy.ofEq tensorThirtyTwo_identity_zero

/-- Every homology object of the two-stage coefficient complex is zero.

\(H_n(F_3F_2(E))=0\).

Source: derived here. -/
theorem tensorThirtyTwo_homology_isZero (n : ℕ) :
    IsZero ((exteriorDiskPairCoefficientComplex ℤ A A F32).homology n) := by
  by_cases hn : n = 1
  · subst n
    exact IsZero.of_iso (tensorThirtyTwo_obj_isZero (diskPairMixedModule ℤ A A))
      (exteriorDiskPairCoefficientHomologyIso ℤ A A F32)
  · exact exteriorDiskPairCoefficient_isZero_homology_of_ne ℤ A A F32 n hn

/-- The coefficient unit for the three-element module is tensoring with its residue unit.

\(\eta_{3,X}(x)=1\otimes x\).

Source: derived here. -/
def tensorThreeUnit : 𝟭 (ModuleCat.{0} ℤ) ⟶ F3 where
  app X := ModuleCat.ofHom (TensorProduct.mk ℤ (ZMod 3) X 1)
  naturality {X Y} f := by
    ext x
    change (1 : ZMod 3) ⊗ₜ[ℤ] f x =
      (TensorProduct.map (LinearMap.id : ZMod 3 →ₗ[ℤ] ZMod 3) f.hom)
        ((1 : ZMod 3) ⊗ₜ[ℤ] x)
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]

/-- After the first coefficient functor, the second unit gives the ordered coefficient
transformation.

\(\eta_{3,F_2(X)}:F_2(X)\to F_3F_2(X)\).

Source: derived here. -/
def secondCoefficientUnit : F2 ⟶ F32 where
  app X := tensorThreeUnit.app (F2.obj X)
  naturality {X Y} f := tensorThreeUnit.naturality (F2.map f)

local notation "secondH" => HomologicalComplex.homologyMap
  ((secondCoefficientUnit.mapHomologicalComplex (ComplexShape.down ℕ)).app
    (exteriorDiskPair ℤ A A)) 1

/-- The coordinate of the image of the first-stage class is the ordered triple unit tensor.

\(\Phi_{F_{32}}H_1(\eta_{3,F_2(E)})(g_2)=1\otimes(1\otimes1)\).

Source: derived here. -/
theorem secondCoefficientUnit_class_coordinate :
    (exteriorDiskPairCoefficientScalarIso ℤ F32).hom (secondH modTwoClass) =
      (1 : ZMod 3) ⊗ₜ[ℤ] ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) := by
  have h := congrArg (fun f => f modTwoClass)
    (exteriorDiskPairCoefficientScalarIso_naturality ℤ F2 secondCoefficientUnit)
  change (exteriorDiskPairCoefficientScalarIso ℤ F32).hom (secondH modTwoClass) =
    secondCoefficientUnit.app A
      ((exteriorDiskPairCoefficientScalarIso ℤ F2).hom modTwoClass) at h
  rw [modTwoClass_coordinate] at h
  exact h

/-- The second coefficient transformation kills the proved nonzero first-stage homology class.

\(H_1(\eta_{3,F_2(E)})(g_2)=0\), while \(g_2\ne0\).

Source: derived here. -/
theorem secondCoefficientUnit_kills_class : secondH modTwoClass = 0 := by
  have h := (tensorThirtyTwo_homology_isZero 1).eq_of_tgt secondH
    (0 : (exteriorDiskPairCoefficientComplex ℤ A A F2).homology 1 ⟶
      (exteriorDiskPairCoefficientComplex ℤ A A F32).homology 1)
  rw [h]
  rfl

/-- The zero endomorphism of the two-stage coefficient complex is a quasi-isomorphism.

\(0:F_3F_2(E)\to F_3F_2(E)\text{ is a quasi-isomorphism}\).

Source: derived here. -/
theorem tensorThirtyTwo_zero_quasiIso :
    HomologicalComplex.QuasiIso
      (0 : exteriorDiskPairCoefficientComplex ℤ A A F32 ⟶
        exteriorDiskPairCoefficientComplex ℤ A A F32) := by
  refine ⟨fun n => ?_⟩
  apply (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap _ n).mpr
  exact (tensorThirtyTwo_homology_isZero n).isIso (tensorThirtyTwo_homology_isZero n) _

end MathlibExtTest.ExteriorDiskPairTwoStageCoefficients
