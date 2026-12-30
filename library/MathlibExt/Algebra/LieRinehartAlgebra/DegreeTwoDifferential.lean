/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.LowDegreeCochain
public import Mathlib.Algebra.Lie.Cochain

/-!
# The degree-two Lie–Rinehart coboundary

The ordinary Lie-module differential on alternating two-cochains restricts to
coefficient-algebra-multilinear alternating forms. The anchor Leibniz rules
cancel the derivatives of a scalar inserted into an input. The maps in degrees
one and two compose to zero by the ordinary Lie-module identity.
-/

public section

open scoped LieRing

namespace LieRinehartCohomology

variable {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]

/-- A three-cochain is a native alternating `A`-trilinear form on `L` with values in `A`,
evaluated on ordered triples. -/
abbrev ThreeCochain (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L] :=
  L [⋀^Fin 3]→ₗ[A] A

/-- Three-cochains are determined by their values on ordered triples. -/
lemma threeCochain_ext {ω η : ThreeCochain A L}
    (h : ∀ x y z, ω ![x, y, z] = η ![x, y, z]) : ω = η := by
  apply AlternatingMap.ext
  intro tuple
  have ht : ![tuple 0, tuple 1, tuple 2] = tuple := by
    funext i
    fin_cases i <;> rfl
  simpa only [ht] using h (tuple 0) (tuple 1) (tuple 2)

private lemma update_pair_left {M : Type*} (x y z : M) :
    Function.update (![x, y] : Fin 2 → M) 0 z = ![z, y] := by
  funext i
  fin_cases i <;> rfl

private lemma update_pair_right {M : Type*} (x y z : M) :
    Function.update (![x, y] : Fin 2 → M) 1 z = ![x, z] := by
  funext i
  fin_cases i <;> rfl

private lemma pair_add_left (ω : TwoCochain A L) (x y z : L) :
    ω ![x + y, z] = ω ![x, z] + ω ![y, z] := by
  simpa only [update_pair_left] using ω.map_update_add ![x, z] 0 x y

private lemma pair_add_right (ω : TwoCochain A L) (x y z : L) :
    ω ![x, y + z] = ω ![x, y] + ω ![x, z] := by
  simpa only [update_pair_right] using ω.map_update_add ![x, y] 1 y z

private lemma pair_smul_left (ω : TwoCochain A L) (a : A) (x y : L) :
    ω ![a • x, y] = a • ω ![x, y] := by
  simpa only [update_pair_left] using ω.map_update_smul ![x, y] 0 a x

private lemma pair_smul_right (ω : TwoCochain A L) (a : A) (x y : L) :
    ω ![x, a • y] = a • ω ![x, y] := by
  simpa only [update_pair_right] using ω.map_update_smul ![x, y] 1 a y

private lemma pair_neg_left (ω : TwoCochain A L) (x y : L) :
    ω ![-x, y] = -ω ![x, y] := by
  simpa only [neg_one_smul] using pair_smul_left ω (-1) x y

private lemma pair_skew (ω : TwoCochain A L) (x y : L) : ω ![x, y] = -ω ![y, x] := by
  have h := twoCochain_apply_diag ω (x + y)
  rw [pair_add_left, pair_add_right ω x x y, pair_add_right ω y x y,
    twoCochain_apply_diag, twoCochain_apply_diag, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

section Differential

variable (R : Type*) [CommRing R] {A L : Type*} [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieAlgebra R L]
  [IsScalarTower R A L] [LieModule R L A]

private def lieTwo (ω : TwoCochain A L) : LieModule.Cohomology.twoCochain R L A :=
  ⟨{ toFun x :=
       { toFun y := ω ![x, y]
         map_add' := pair_add_right ω x
         map_smul' r y := by
           change ω ![x, r • y] = r • ω ![x, y]
           rw [← algebraMap_smul A r y, pair_smul_right, algebraMap_smul] }
     map_add' x y := LinearMap.ext (pair_add_left ω x y)
     map_smul' r x := by
       apply LinearMap.ext
       intro y
       change ω ![r • x, y] = r • ω ![x, y]
       rw [← algebraMap_smul A r x, pair_smul_left, algebraMap_smul] }, twoCochain_apply_diag ω⟩

omit [LieRingModule L A] [LieModule R L A] in
private lemma lieTwo_apply (ω : TwoCochain A L) (x y : L) :
    lieTwo R ω x y = ω ![x, y] := rfl

private def value (ω : TwoCochain A L) (x y z : L) : A :=
  LieModule.Cohomology.d₂₃ R L A (lieTwo R ω) x y z

private lemma value_eq (ω : TwoCochain A L) (x y z : L) :
    value R ω x y z = ⁅x, ω ![y, z]⁆ - ⁅y, ω ![x, z]⁆ + ⁅z, ω ![x, y]⁆ -
      ω ![⁅x, y⁆, z] + ω ![⁅x, z⁆, y] - ω ![⁅y, z⁆, x] := by
  simp only [value, LieModule.Cohomology.d₂₃_apply, lieTwo_apply]

private lemma value_rotate (ω : TwoCochain A L) (x y z : L) :
    value R ω x y z = value R ω y z x := by
  rw [value_eq, value_eq, pair_skew ω z x, pair_skew ω y x, ← lie_skew y x, ← lie_skew z x]
  simp only [lie_neg, pair_neg_left]
  abel

private lemma value_diag (ω : TwoCochain A L) (x z : L) : value R ω x x z = 0 := by
  rw [value_eq]
  simp only [twoCochain_apply_diag, lie_zero, lie_self]
  have hz : ω ![0, z] = 0 := by
    simpa only [zero_smul] using pair_smul_left ω 0 x z
  rw [hz]
  abel

end Differential

section Differential

variable (R : Type*) [CommRing R] {A L : Type*} [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieAlgebra R L]
  [LieRinehartAlgebra R A L]

private lemma value_smul_last (ω : TwoCochain A L) (a : A) (x y z : L) :
    value R ω x y (a • z) = a • value R ω x y z := by
  rw [value_eq, value_eq]
  simp only [pair_smul_right, LieRinehartRing.lie_smul_eq_mul,
    LieRinehartRing.leibniz_smul_right, pair_add_left, pair_smul_left, smul_eq_mul,
    LieRinehartRing.leibniz_mul_right, pair_skew ω z y, pair_skew ω z x]
  ring

private lemma index_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma idx01 : (0 : Fin 3) ≠ 1 := by decide
private lemma idx02 : (0 : Fin 3) ≠ 2 := by decide
private lemma idx12 : (1 : Fin 3) ≠ 2 := by decide

private def dForm (ω : TwoCochain A L) : ThreeCochain A L where
  toFun v := value R ω (v 0) (v 1) (v 2)
  map_update_add' v i x y := by
    have h₀ : value R ω (x + y) (v 1) (v 2) =
        value R ω x (v 1) (v 2) + value R ω y (v 1) (v 2) := by
      simp only [value, map_add, LinearMap.add_apply]
    have h₁ : value R ω (v 0) (x + y) (v 2) =
        value R ω (v 0) x (v 2) + value R ω (v 0) y (v 2) := by
      simp only [value, map_add, LinearMap.add_apply]
    have h₂ : value R ω (v 0) (v 1) (x + y) =
        value R ω (v 0) (v 1) x + value R ω (v 0) (v 1) y := by
      simp only [value, map_add]
    rcases index_cases i with rfl | rfl | rfl
    · simpa only [Function.update_self, Function.update_of_ne idx01.symm,
        Function.update_of_ne idx02.symm] using h₀
    · simpa only [Function.update_self, Function.update_of_ne idx01,
        Function.update_of_ne idx12.symm] using h₁
    · simpa only [Function.update_self, Function.update_of_ne idx02,
        Function.update_of_ne idx12] using h₂
  map_update_smul' v i a x := by
    have h₀ : value R ω (a • x) (v 1) (v 2) = a • value R ω x (v 1) (v 2) := by
      rw [value_rotate R ω (a • x), value_rotate R ω x, value_smul_last]
    have h₁ : value R ω (v 0) (a • x) (v 2) = a • value R ω (v 0) x (v 2) := by
      rw [← value_rotate R ω (v 2) (v 0) (a • x),
        ← value_rotate R ω (v 2) (v 0) x, value_smul_last]
    rcases index_cases i with rfl | rfl | rfl
    · simpa only [Function.update_self, Function.update_of_ne idx01.symm,
        Function.update_of_ne idx02.symm, RingHom.id_apply] using h₀
    · simpa only [Function.update_self, Function.update_of_ne idx01,
        Function.update_of_ne idx12.symm, RingHom.id_apply] using h₁
    · simpa only [Function.update_self, Function.update_of_ne idx02,
        Function.update_of_ne idx12, RingHom.id_apply] using value_smul_last R ω a (v 0) (v 1) x
  map_eq_zero_of_eq' v i j heq hne := by
    change value R ω (v 0) (v 1) (v 2) = 0
    rcases index_cases i with rfl | rfl | rfl <;>
      rcases index_cases j with rfl | rfl | rfl <;> try exact (hne rfl).elim
    · change v 0 = v 1 at heq
      rw [heq, value_diag]
    · change v 0 = v 2 at heq
      rw [heq, ← value_rotate R ω (v 2) (v 2) (v 1), value_diag]
    · change v 1 = v 0 at heq
      rw [heq, value_diag]
    · change v 1 = v 2 at heq
      rw [heq, value_rotate R ω (v 0), value_diag]
    · change v 2 = v 0 at heq
      rw [heq, ← value_rotate R ω (v 0) (v 0) (v 1), value_diag]
    · change v 2 = v 1 at heq
      rw [heq, value_rotate R ω (v 0), value_diag]

/-- The `R`-linear degree-two coboundary of an alternating `A`-bilinear cochain is the
alternating `A`-trilinear form with anchor terms in signs `+, −, +` and bracket terms
in signs `−, +, −`, in the order of the pairs `(x,y)`, `(x,z)`, `(y,z)`. -/
def d₂₃ : TwoCochain A L →ₗ[R] ThreeCochain A L where
  toFun := dForm R
  map_add' ω η := by
    apply threeCochain_ext
    intro x y z
    change value R (ω + η) x y z = value R ω x y z + value R η x y z
    simp only [value_eq, add_apply, lie_add]
    abel
  map_smul' r ω := by
    apply threeCochain_ext
    intro x y z
    change value R (r • ω) x y z = r • value R ω x y z
    simp only [value_eq, smul_apply, lie_smul, smul_add, smul_sub]

/-- The value on `(x,y,z)` has three anchor terms and three signed bracket terms. -/
@[simp] lemma d₂₃_apply (ω : TwoCochain A L) (x y z : L) :
    d₂₃ R ω ![x, y, z] = ⁅x, ω ![y, z]⁆ - ⁅y, ω ![x, z]⁆ + ⁅z, ω ![x, y]⁆ -
      ω ![⁅x, y⁆, z] + ω ![⁅x, z⁆, y] - ω ![⁅y, z⁆, x] := by
  exact value_eq R ω x y z

/-- The degree-two coboundary annihilates degree-one coboundaries. Forgetting to ordinary
Lie-module cochains identifies the calculation with Mathlib's `d₂₃_comp_d₁₂`. -/
lemma d₂₃_comp_d₁₂ : (d₂₃ R).comp (d₁₂ R (A := A) (L := L)) = 0 := by
  apply LinearMap.ext
  intro α
  apply threeCochain_ext
  intro x y z
  let β : LieModule.Cohomology.oneCochain R L A := α.restrictScalars R
  have h : lieTwo R (d₁₂ R α) = LieModule.Cohomology.d₁₂ R L A β := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change lieTwo R (d₁₂ R α) u v = LieModule.Cohomology.d₁₂ R L A β u v
    rw [lieTwo_apply, d₁₂_apply, LieModule.Cohomology.d₁₂_apply_apply]
    rfl
  have hz := DFunLike.congr_fun (LieModule.Cohomology.d₂₃_comp_d₁₂ R L A) β
  change LieModule.Cohomology.d₂₃ R L A (lieTwo R (d₁₂ R α)) x y z = 0
  rw [h]
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hz x) y) z

end Differential

end LieRinehartCohomology
