/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.MooreCollapse.Image
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The marked homology map in degree twice the lower degree plus one
-/

public noncomputable section
open CategoryTheory HomologicalComplex
namespace ChainComplex.MooreCollapse
variable (m n : ℕ) (hn : 0 < n)

private abbrev line {V : ModuleCat.{0} ℤ} (v : V) : ℤ →ₗ[ℤ] V := LinearMap.toSpanSingleton ℤ V v
private lemma line_apply {V : ModuleCat.{0} ℤ} (v : V) (z : ℤ) : line v z = z • v := by
  exact int_smul_eq_zsmul V.isModule z v

private lemma next : (ComplexShape.down ℕ).next (degree n) = n + n := by simp [degree]
private lemma mixed_closed (hn : 0 < n) (z : ℤ) :
    (square m n).d (degree n) (n+n) (line (V := (square m n).X _) (mixed m n) z) = 0 := by
  rw [line_apply]
  change ((square m n).d _ (n+n)).hom (z • mixed m n) = 0
  rw [map_zsmul, mixed_cycle m n hn, zsmul_zero]
private lemma image_closed (hn : 0 < n) (z : ℤ) :
    (landing m n).d (degree n) (n+n) (line (V := (landing m n).X _) (imageCell m n) z) = 0 := by
  have hc := (induced m n).d_apply_eq_zero_of_d_apply_eq_zero _ _ (mixed m n) (mixed_cycle m n hn)
  rw [line_apply]
  change ((landing m n).d _ (n+n)).hom (z • imageCell m n) = 0
  rw [map_zsmul, ← mixed_image, hc, zsmul_zero]

def sourceClass (hn : 0 < n) : ℤ →ₗ[ℤ] (square m n).homology (degree n) :=
  (square m n).moduleCatHomologyClass (next n) _ (mixed_closed m n hn)

def targetClass (hn : 0 < n) : ℤ →ₗ[ℤ] (landing m n).homology (degree n) :=
  (landing m n).moduleCatHomologyClass (next n) _ (image_closed m n hn)

lemma class_image (z : ℤ) :
    homologyMap (induced m n) (degree n) (sourceClass m n hn z) = targetClass m n hn z := by
  apply homologyMap_moduleCatHomologyClass (next n) _ (mixed_closed m n hn) (induced m n) _
    (image_closed m n hn) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) _ z
  intro a; rw [line_apply, line_apply, LinearMap.id_apply]
  change ((induced m n).f _).hom (a • mixed m n) = a • imageCell m n
  rw [map_zsmul, mixed_image]

private lemma sign_square : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
private lemma divides_signed (a z : ℤ) (h : a * ((-1 : ℤ) ^ (n + 1) * m) = z) : (m : ℤ) ∣ z :=
  ⟨a * (-1 : ℤ) ^ (n + 1), by rw [← h]; ring⟩
private lemma unsigned (z : ℤ) : (z * (-1 : ℤ) ^ (n + 1)) * ((-1 : ℤ) ^ (n + 1) * m) = m * z := by
  calc
    _ = z * ((-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1)) * m := by ring
    _ = _ := by rw [sign_square, mul_one, mul_comm]

lemma target_zero (z : ℤ) : targetClass m n hn z = 0 ↔ (m : ℤ) ∣ z := by
  rw [targetClass, moduleCatHomologyClass_eq_zero_iff _ _ _ _ (show
    (ComplexShape.down ℕ).prev (degree n) = degree n + 1 from by simp)]
  constructor
  · rintro ⟨y, hy⟩; obtain ⟨a, rfl⟩ := imageTop_spans m n y
    rw [line_apply] at hy
    change ((landing m n).d _ _).hom (a • imageTop m n) = z • imageCell m n at hy
    rw [map_zsmul, imageTop_d, ← mul_zsmul] at hy
    exact divides_signed m n a z (image_faithful m n hy)
  · rintro ⟨a, rfl⟩; refine ⟨(a * (-1 : ℤ) ^ (n + 1)) • imageTop m n, ?_⟩
    change ((landing m n).d _ _).hom (_ • imageTop m n) = _
    rw [map_zsmul, imageTop_d, ← mul_zsmul, unsigned, line_apply]

lemma source_zero (z : ℤ) : sourceClass m n hn z = 0 ↔ (m : ℤ) ∣ z := by
  constructor
  · intro h; apply (target_zero m n hn z).mp
    rw [← class_image, h]; exact map_zero _
  · rintro ⟨a, rfl⟩; rw [sourceClass, moduleCatHomologyClass_eq_zero_iff _ _ _ _ (show
      (ComplexShape.down ℕ).prev (degree n) = degree n + 1 from by simp)]
    refine ⟨(a * (-1 : ℤ) ^ (n + 1)) • topCell m n, ?_⟩
    change ((square m n).d _ _).hom (_ • topCell m n) = _
    rw [map_zsmul, top_d, ← mul_zsmul, unsigned, line_apply]

private lemma target_onto : Function.Surjective (targetClass m n hn) :=
  (landing m n).moduleCatHomologyClass_surjective (next n) _ (image_closed m n hn)
    (fun x _ => by simpa only [line_apply] using image_spans m n x)

def residue (hn : 0 < n) : (landing m n).homology (degree n) ≃+ ZMod m :=
  let f := (targetClass m n hn).toAddMonoidHom
  let v : {g : ℤ →+ (landing m n).homology (degree n) // g m = 0} :=
    ⟨f, (target_zero m n hn _).mpr dvd_rfl⟩
  (AddEquiv.ofBijective (ZMod.lift m v) ⟨(ZMod.lift_injective m).mpr fun z hz =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ((target_zero m n hn z).mp hz), fun y => by
      obtain ⟨z, rfl⟩ := target_onto m n hn y; exact ⟨(z : ZMod m), ZMod.lift_coe m v z⟩⟩).symm

/-- **The product collapse gives the positive residue generator in the target homology.**
For $n>0$, collapsing the first lower Moore cell sends the class of
$b\otimes a+(-1)^{n+1}a\otimes b$ to $1$ in a marked $\mathbb Z/m$ coordinate of the
sphere–Moore target in degree $2n+1$. A multiple of this class is zero exactly when its
coefficient is divisible by $m$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 3, printed p. 280. The cellular residue coordinate is derived here; at $m=0$
the same algebraic formulas use $\mathbb Z/0=\mathbb Z$. -/
lemma residue_image (z : ℤ) : residue m n hn (homologyMap (induced m n) (degree n)
    (sourceClass m n hn z)) = (z : ZMod m) := by
  rw [class_image]; apply (residue m n hn).symm.injective; rw [AddEquiv.symm_apply_apply]
  exact (ZMod.lift_coe m ⟨(targetClass m n hn).toAddMonoidHom, (target_zero m n hn _).mpr dvd_rfl⟩
    z).symm

end ChainComplex.MooreCollapse
