/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.SingleObj

public import MathlibExt.Algebra.Homology.MixedComplex.KernelsAndCokernels
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.NormNum

/-!
# Mixed-complex clients

These clients check object extensionality, inference in independent universes,
the additive forgetful functor, degree-dependent morphisms, and the mixed
sign identity with both differentials and mixed operators nonzero.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Preadditive

namespace MixedComplexTests

section Generic

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]

example : Category.{v} (MixedComplex C) := inferInstance
example : Preadditive (MixedComplex C) := inferInstance
example : (MixedComplex.underlyingFunctor C).Faithful := inferInstance
example : (MixedComplex.underlyingFunctor C).Additive := inferInstance
example (M N : MixedComplex C) : AddCommGroup (M ⟶ N) := inferInstance

/-- Equality uses the two meaningful fields, independently of their proof laws. -/
example (M N : MixedComplex C) (h : M.underlying = N.underlying)
    (hB : HEq M.B N.B) : M = N := by
  apply MixedComplex.ext <;> assumption

example {M N : MixedComplex C} (f g : M ⟶ N)
    (h : ∀ n, f.underlying.f n = g.underlying.f n) : f = g := by
  ext n
  exact h n

example {M N : MixedComplex C} :
    (MixedComplex.underlyingFunctor C).map (0 : M ⟶ N) = 0 := by simp

example {M N : MixedComplex C} (f g : M ⟶ N) :
    (MixedComplex.underlyingFunctor C).map (f + g) =
      (MixedComplex.underlyingFunctor C).map f +
        (MixedComplex.underlyingFunctor C).map g := by simp

example {M N : MixedComplex C} (f : M ⟶ N) :
    (MixedComplex.underlyingFunctor C).map (-f) =
      -(MixedComplex.underlyingFunctor C).map f := by simp

example {M N : MixedComplex C} (f g : M ⟶ N) :
    (MixedComplex.underlyingFunctor C).map (f - g) =
      (MixedComplex.underlyingFunctor C).map f -
        (MixedComplex.underlyingFunctor C).map g := by simp

example {M N : MixedComplex C} (f : M ⟶ N) (a : ℕ) :
    (MixedComplex.underlyingFunctor C).map (a • f) =
      a • (MixedComplex.underlyingFunctor C).map f := by simp

example {M N : MixedComplex C} (f : M ⟶ N) (a : ℤ) :
    (MixedComplex.underlyingFunctor C).map (a • f) =
      a • (MixedComplex.underlyingFunctor C).map f := by simp

end Generic

section Scalars

private abbrev ScalarCat := SingleObj ℤ
private def scalar {X Y : ScalarCat} (a : ℤ) : X ⟶ Y := a

private noncomputable def zeroComplex : ChainComplex ScalarCat ℕ where
  X _ := SingleObj.star ℤ
  d _ _ := 0

private noncomputable def scalarMixed (a : ℤ) : MixedComplex ScalarCat where
  underlying := zeroComplex
  B
    | 0 => a
    | _ + 1 => 0
  B_sq n := by cases n <;> simp
  B_b_zero := by simp [zeroComplex]
  anticomm n := by simp [zeroComplex]

private noncomputable abbrev M : MixedComplex ScalarCat := scalarMixed 2
private noncomputable abbrev N : MixedComplex ScalarCat := scalarMixed 3
private noncomputable abbrev P : MixedComplex ScalarCat := scalarMixed 5

private noncomputable def fMN : M ⟶ N where
  underlying :=
    { f
        | 0 => scalar 4
        | _ + 1 => scalar 6 }
  comm_B' n := by
    cases n with
    | zero =>
        change (3 : ℤ) * 4 = 6 * 2
        norm_num
    | succ n =>
        change (0 : ℤ) * 6 = 6 * 0
        norm_num

private noncomputable def gNP : N ⟶ P where
  underlying :=
    { f
        | 0 => scalar 6
        | _ + 1 => scalar 10 }
  comm_B' n := by
    cases n with
    | zero =>
        change (5 : ℤ) * 6 = 10 * 3
        norm_num
    | succ n =>
        change (0 : ℤ) * 10 = 10 * 0
        norm_num

example : M.B 0 ≠ 0 := by
  change (2 : ℤ) ≠ 0
  norm_num

example : fMN.underlying.f 0 ≫ N.B 0 = M.B 0 ≫ fMN.underlying.f 1 :=
  fMN.comm_B 0

/-- Reversing source and target operators gives an actually false equation. -/
example : N.B 0 ≫ fMN.underlying.f 1 ≠ fMN.underlying.f 0 ≫ M.B 0 := by
  change (6 : ℤ) * 3 ≠ 2 * 4
  norm_num

example : (fMN ≫ gNP).underlying.f 0 = (24 : ℤ) := by
  change (6 : ℤ) * 4 = 24
  norm_num

example : (fMN ≫ gNP).underlying.f 1 = (60 : ℤ) := by
  change (10 : ℤ) * 6 = 60
  norm_num

example : (fMN ≫ gNP).underlying.f 0 ≫ P.B 0 =
    M.B 0 ≫ (fMN ≫ gNP).underlying.f 1 :=
  (fMN ≫ gNP).comm_B 0

example : ((5 : ℤ) • fMN).underlying.f 0 = (20 : ℤ) := by
  change (5 : ℤ) • (4 : ℤ) = 20
  norm_num

private noncomputable def boundaryUnderlying : ChainComplex ScalarCat ℕ :=
  ChainComplex.of (fun _ => SingleObj.star ℤ)
    (fun n => if n = 0 then (1 : ℤ) else 0)
    (by intro n; cases n <;> simp)

/-- The separate degree-zero relation rules out this proposed nonzero B₀. -/
example : (scalar (X := boundaryUnderlying.X 0) (Y := boundaryUnderlying.X 1) 2 ≫
    boundaryUnderlying.d 1 0) ≠ 0 := by
  change (2 : ℤ) ≠ 0
  norm_num

end Scalars

section Signs

private abbrev ZMod := ModuleCat.of ℤ ℤ
private abbrev Z2Mod := ModuleCat.of ℤ (ℤ × ℤ)
private abbrev ZeroMod := ModuleCat.of ℤ (Fin 0 → ℤ)

private noncomputable abbrev fstHom : Z2Mod ⟶ ZMod :=
  ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)

private noncomputable abbrev inrHom : ZMod ⟶ Z2Mod :=
  ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)

@[simp]
private theorem inr_comp_fst : inrHom ≫ fstHom = 0 := by
  ext
  rfl

private noncomputable abbrev X : ℕ → ModuleCat ℤ
  | 0 => ZMod
  | 1 => Z2Mod
  | 2 => ZMod
  | _ => ZeroMod

private noncomputable abbrev differential : ∀ n : ℕ, X (n + 1) ⟶ X n
  | 0 => fstHom
  | 1 => inrHom
  | _ + 2 => 0

private theorem differential_sq (n : ℕ) :
    differential (n + 1) ≫ differential n = 0 := by
  rcases n with (_ | _ | n)
  · exact inr_comp_fst
  · exact Limits.zero_comp
  · exact Limits.zero_comp

private noncomputable abbrev underlying : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of X differential differential_sq

@[simp]
private theorem underlying_d (n : ℕ) :
    underlying.d (n + 1) n = differential n :=
  ChainComplex.of_d X differential n

private noncomputable abbrev signedB :
    ∀ n : ℕ, underlying.X n ⟶ underlying.X (n + 1)
  | 0 => inrHom
  | 1 => -fstHom
  | _ + 2 => 0

private noncomputable def signed : MixedComplex (ModuleCat ℤ) where
  underlying := underlying
  B := signedB
  B_sq n := by
    rcases n with (_ | _ | n)
    · rw [show signedB 0 = inrHom by rfl, show signedB 1 = -fstHom by rfl,
        comp_neg, inr_comp_fst, neg_zero]
    · exact Limits.comp_zero
    · exact Limits.comp_zero
  B_b_zero := by
    rw [underlying_d]
    exact inr_comp_fst
  anticomm n := by
    rw [underlying_d, underlying_d]
    rcases n with (_ | _ | n)
    · rw [show signedB 1 = -fstHom by rfl,
        show differential 1 = inrHom by rfl,
        show differential 0 = fstHom by rfl,
        show signedB 0 = inrHom by rfl, neg_comp]
      exact neg_add_cancel _
    · simp [signedB, differential]
    · simp [signedB, differential]

example : (differential 0).hom ((1, 0) : ℤ × ℤ) = (1 : ℤ) := rfl
example : (differential 1).hom (1 : ℤ) = ((0, 1) : ℤ × ℤ) := rfl
example : (signedB 0).hom (1 : ℤ) = ((0, 1) : ℤ × ℤ) := rfl
example : (signedB 1).hom ((1, 0) : ℤ × ℤ) = (-1 : ℤ) := rfl

example (n : ℕ) : signed.B n ≫ signed.B (n + 1) = 0 := signed.B_comp_B n
example : signed.B 0 ≫ signed.underlying.d 1 0 = 0 := signed.B_zero_comp_d

example (n : ℕ) :
    signed.B (n + 1) ≫ signed.underlying.d (n + 2) (n + 1) +
      signed.underlying.d (n + 1) n ≫ signed.B n = 0 :=
  signed.B_comp_d_add_d_comp_B n

/-- Replacing the negative sign by a positive sign gives (0,2), not zero. -/
example : fstHom ≫ inrHom + fstHom ≫ inrHom ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : Z2Mod ⟶ Z2Mod => f.hom ((1, 0) : ℤ × ℤ)) h
  change ((0, 2) : ℤ × ℤ) = (0, 0) at h1
  norm_num at h1


/-- Scalar multiplication on the same signed complex is a mixed-complex morphism. -/
private noncomputable def threeMultiple : signed ⟶ signed :=
  (3 : ℤ) • 𝟙 signed

private theorem threeMultiple_f (n : ℕ) :
    threeMultiple.underlying.f n = (3 : ℤ) • 𝟙 (signed.underlying.X n) := by
  simp only [threeMultiple, MixedComplex.zsmul_underlying, MixedComplex.id_underlying,
    HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f]

private noncomputable abbrev signedQuotient := cokernel threeMultiple

private noncomputable abbrev quotientZero : ZMod ⟶ signedQuotient.underlying.X 0 :=
  (cokernel.π threeMultiple).underlying.f 0

private abbrev Residues := ModuleCat.of ℤ (_root_.ZMod 3)

private def reduction : ZMod ⟶ Residues :=
  ModuleCat.ofHom (Int.castAddHom (_root_.ZMod 3)).toIntLinearMap

private theorem threeMultiple_comp_reduction : threeMultiple.underlying.f 0 ≫ reduction = 0 := by
  let m : ZMod ⟶ ZMod := threeMultiple.underlying.f 0
  have hm := threeMultiple_f 0
  change m = (3 : ℤ) • 𝟙 ZMod at hm
  change m ≫ (reduction : ZMod ⟶ Residues) = (0 : ZMod ⟶ Residues)
  rw [hm, zsmul_comp, Category.id_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : ℤ) • (x : _root_.ZMod 3) = 0
  simp only [zsmul_eq_mul, show ((3 : ℤ) : _root_.ZMod 3) = 0 by decide, zero_mul]

private noncomputable def quotientZeroRead : signedQuotient.underlying.X 0 ⟶ Residues :=
  MixedComplex.componentCokernelDesc threeMultiple 0 reduction threeMultiple_comp_reduction

private theorem quotientZero_read_one :
    quotientZeroRead.hom (quotientZero.hom (1 : ℤ)) = (1 : _root_.ZMod 3) := by
  have h : quotientZero ≫ quotientZeroRead = reduction :=
    MixedComplex.π_componentCokernelDesc threeMultiple 0 reduction threeMultiple_comp_reduction
  have hx := congrArg (fun g : ZMod ⟶ Residues => g.hom (1 : ℤ)) h
  change quotientZeroRead.hom (quotientZero.hom (1 : ℤ)) = ((1 : ℤ) : _root_.ZMod 3) at hx
  simpa only [Int.cast_one] using hx

private theorem quotientZero_one_ne_zero : quotientZero.hom (1 : ℤ) ≠ 0 := by
  intro h
  have hr := quotientZero_read_one
  rw [h, map_zero] at hr
  exact zero_ne_one hr

private theorem quotientZero_one_torsion : (3 : ℤ) • quotientZero.hom (1 : ℤ) = 0 := by
  let m : ZMod ⟶ ZMod := threeMultiple.underlying.f 0
  let q : ZMod ⟶ signedQuotient.underlying.X 0 := quotientZero
  have h := congrArg (fun g : signed ⟶ signedQuotient => g.underlying.f 0)
    (cokernel.condition threeMultiple)
  change m ≫ q = (0 : ZMod ⟶ signedQuotient.underlying.X 0) at h
  have hx := congrArg (fun g : ZMod ⟶ signedQuotient.underlying.X 0 => g.hom (1 : ℤ)) h
  change q.hom (m.hom (1 : ℤ)) = 0 at hx
  have hm := threeMultiple_f 0
  change m = (3 : ℤ) • 𝟙 ZMod at hm
  have hm1 := congrArg (fun g : ZMod ⟶ ZMod => g.hom (1 : ℤ)) hm
  change m.hom (1 : ℤ) = (3 : ℤ) • (1 : ℤ) at hm1
  rw [hm1, map_zsmul] at hx
  exact hx

/-- The cokernel in mixed complexes has a nonzero torsion class in degree zero. -/
example : quotientZero.hom (1 : ℤ) ≠ 0 ∧ (3 : ℤ) • quotientZero.hom (1 : ℤ) = 0 :=
  ⟨quotientZero_one_ne_zero, quotientZero_one_torsion⟩

/-- The actual degree-zero cokernel quotient has no linear section. -/
example : ¬ ∃ s : signedQuotient.underlying.X 0 ⟶ ZMod,
    s ≫ quotientZero = 𝟙 (signedQuotient.underlying.X 0) := by
  rintro ⟨s, hs⟩
  let x : signedQuotient.underlying.X 0 := quotientZero.hom (1 : ℤ)
  have hx : (3 : ℤ) • x = 0 := quotientZero_one_torsion
  have hsx : (3 : ℤ) * s.hom x = 0 := by
    rw [← Int.zsmul_eq_mul, ← map_zsmul, hx, map_zero]
  have hs0 : s.hom x = 0 := (mul_eq_zero.mp hsx).resolve_left (by norm_num)
  have he := congrArg (fun f : signedQuotient.underlying.X 0 ⟶ signedQuotient.underlying.X 0 =>
    f.hom x) hs
  change quotientZero.hom (s.hom x) = x at he
  exact quotientZero_one_ne_zero (by
    rw [hs0, map_zero] at he
    exact he.symm)

/-- The quotient mixed operator sends the given degree-one class to the class of the negative unit. -/
example :
    (signedQuotient.B 1).hom (((cokernel.π threeMultiple).underlying.f 1).hom ((1, 0) : ℤ × ℤ)) =
      ((cokernel.π threeMultiple).underlying.f 2).hom (-1 : ℤ) := by
  have h := (cokernel.π threeMultiple).comm_B 1
  exact congrArg (fun f : Z2Mod ⟶ signedQuotient.underlying.X 2 => f.hom ((1, 0) : ℤ × ℤ)) h

open scoped TensorProduct

/-- After tensoring the original degree-zero map with ZMod 3, it kills a nonzero tensor. -/
example :
    let u : _root_.ZMod 3 ⊗[ℤ] ℤ := (1 : _root_.ZMod 3) ⊗ₜ[ℤ] (1 : ℤ)
    u ≠ 0 ∧ TensorProduct.map LinearMap.id (threeMultiple.underlying.f 0).hom u = 0 := by
  let e := TensorProduct.rid ℤ (_root_.ZMod 3)
  have hu : e ((1 : _root_.ZMod 3) ⊗ₜ[ℤ] (1 : ℤ)) = 1 := by simp [e]
  refine ⟨?_, ?_⟩
  · intro h
    rw [h, map_zero] at hu
    exact zero_ne_one hu
  · apply e.injective
    let m : ZMod ⟶ ZMod := threeMultiple.underlying.f 0
    let g : ℤ →ₗ[ℤ] ℤ := m.hom
    have hm := threeMultiple_f 0
    change m = (3 : ℤ) • 𝟙 ZMod at hm
    have hg := congrArg (fun k : ZMod ⟶ ZMod => k.hom (1 : ℤ)) hm
    change g (1 : ℤ) = (3 : ℤ) • (1 : ℤ) at hg
    change e (TensorProduct.map (LinearMap.id : _root_.ZMod 3 →ₗ[ℤ] _root_.ZMod 3) g
      ((1 : _root_.ZMod 3) ⊗ₜ[ℤ] (1 : ℤ))) = e 0
    rw [TensorProduct.map_tmul, LinearMap.id_apply, hg]
    change TensorProduct.rid ℤ (_root_.ZMod 3)
      ((1 : _root_.ZMod 3) ⊗ₜ[ℤ] ((3 : ℤ) • (1 : ℤ))) = e 0
    rw [TensorProduct.rid_tmul, map_zero, show ((3 : ℤ) • (1 : ℤ)) = 3 by norm_num]
    simp only [zsmul_eq_mul, show ((3 : ℤ) : _root_.ZMod 3) = 0 by decide, zero_mul]

/-- The canonical kernel inclusion has the degree-one universal property on the same coefficient
complex. -/
example : IsLimit (MixedComplex.componentKernelFork threeMultiple 1) :=
  MixedComplex.componentKernelIsLimit threeMultiple 1

end Signs

#print axioms MixedComplex.ext
#print axioms MixedComplex.Hom.comp
#print axioms MixedComplex.instCategory
#print axioms MixedComplex.instPreadditive
#print axioms MixedComplex.underlyingFunctor
#print axioms MixedComplex.instFaithfulChainComplexNatUnderlyingFunctor
#print axioms MixedComplex.instAdditiveChainComplexNatUnderlyingFunctor

end MixedComplexTests
