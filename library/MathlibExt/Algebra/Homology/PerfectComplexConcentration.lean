/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import MathlibExt.Algebra.Homology.DerivedCategory.ConcentratedEndomorphism
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Self-extensions of complexes of finite projective modules after extension of scalars

Let `P` be a bounded complex of finite projective modules over a commutative ring `A`, and let `T`
be an additive functor from `A`-modules to an abelian category that is linear over an `A`-algebra
`B`, compatible with the action of `A` on the coordinate ring. If the base change of `P` to the
residue field of every prime ideal of `A` below a prime ideal of `B` is exact away from one degree,
then the image of `P` under `T` has no negative self-extensions. In the other direction, assume that
`B` is the residue field of a prime ideal of `A` and that `T` does not send `A` to zero. If the
image of `P` under `T` has no negative self-extensions, then the base change of `P` to `B` is exact
away from one degree.
-/

open CategoryTheory CategoryTheory.Limits

universe t u v w

public section

namespace MathlibExt.Algebra.Homology.PerfectComplexConcentration

variable {A : Type u} [CommRing A]

section module

variable (V W : ModuleCat.{u} A) [Module.Finite A V] [Module.Projective A V]

private theorem exists_dual_basis : ∃ (n : ℕ) (s : Fin n → (V ⟶ ModuleCat.of A A))
    (p : Fin n → (ModuleCat.of A A ⟶ V)), ∑ i, s i ≫ p i = 𝟙 V := by
  obtain ⟨n, f, g, _, _, h⟩ := Module.Finite.exists_comp_eq_id_of_projective A V
  refine ⟨n, fun i => ModuleCat.ofHom (LinearMap.proj i ∘ₗ g),
    fun i => ModuleCat.ofHom (f ∘ₗ LinearMap.single A (fun _ => A) i), ?_⟩
  ext x
  have hx := LinearMap.congr_fun h x
  have h₁ : ∑ i, LinearMap.single A (fun _ => A) i (g x i) = g x :=
    LinearMap.sum_single_apply (φ := fun _ => A) (g x)
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, LinearMap.proj_apply, ModuleCat.hom_id, LinearMap.id_apply]
  rw [← map_sum, h₁]
  exact hx

variable {V W} {M : Type v} [Category.{w} M] [Preadditive M] (T : ModuleCat.{u} A ⥤ M) [T.Additive]

variable (V) in
-- If an additive functor from modules over a commutative ring `A` to a preadditive category sends
-- `A` to a projective object, then it sends every finite projective module to a projective object.
theorem projective_map_of_finite_projective (h : Projective (T.obj (ModuleCat.of A A))) :
    Projective (T.obj V) where
  factors {E X} f e _ := by
    obtain ⟨n, s, p, hsp⟩ := exists_dual_basis V
    refine ⟨∑ i, T.map (s i) ≫ Projective.factorThru (T.map (p i) ≫ f) e, ?_⟩
    simp only [Preadditive.sum_comp, Category.assoc, Projective.factorThru_comp]
    simp only [← Category.assoc, ← Preadditive.sum_comp, ← T.map_comp, ← T.map_sum, hsp, T.map_id,
      Category.id_comp]

variable {B : Type u} [CommRing B] [Linear B M] (f : A →+* B)
  (hT : ∀ a : A, T.map (a • 𝟙 (ModuleCat.of A A)) = f a • 𝟙 (T.obj (ModuleCat.of A A)))

include hT in
/-- A functor that is semilinear on the coordinate ring is semilinear on maps out of finite
projective modules. -/
private theorem map_smul_of_finite_projective (a : A) (g : V ⟶ W) :
    T.map (a • g) = f a • T.map g := by
  obtain ⟨n, s, p, hsp⟩ := exists_dual_basis V
  have h₁ (i : Fin n) : T.map (s i ≫ (a • 𝟙 (ModuleCat.of A A)) ≫ p i) =
      f a • T.map (s i ≫ p i) := by
    rw [T.map_comp, T.map_comp, hT, T.map_comp]
    simp
  have h₂ : ∑ i, s i ≫ (a • 𝟙 (ModuleCat.of A A)) ≫ p i = a • 𝟙 V := by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← Finset.smul_sum, hsp]
  have h₃ : T.map (a • 𝟙 V) = f a • 𝟙 (T.obj V) := by
    rw [← h₂, T.map_sum]
    simp only [h₁, ← Finset.smul_sum]
    rw [← T.map_sum, hsp, T.map_id]
  rw [show a • g = (a • 𝟙 V) ≫ g by simp, T.map_comp, h₃]
  simp

end module

section field

open TensorProduct

variable {K : Type u} [Field K] [Algebra A K]

private theorem algebraMap_eq_zero_of_tmul_eq_zero {W : Type*} [AddCommGroup W] [Module A W] {w : W}
    (hw : (1 : K) ⊗ₜ[A] w = 0) (l : W →ₗ[A] A) : algebraMap A K (l w) = 0 := by
  have h := congrArg (fun z => Algebra.TensorProduct.rid A K K (l.baseChange K z)) hw
  simpa [Algebra.smul_def] using h

variable {V W : ModuleCat.{u} A} [Module.Finite A V] [Module.Projective A V] [Module.Finite A W]
  [Module.Projective A W]

/-- A linear map between finite projective modules that vanishes after base change to a field `K` is
sent to zero by every additive functor to a `K`-linear category that is semilinear on the coordinate
ring. -/
private theorem map_eq_zero_of_tmul_eq_zero {M : Type v} [Category.{w} M] [Preadditive M]
    [Linear K M] (T : ModuleCat.{u} A ⥤ M) [T.Additive]
    (hT : ∀ a : A, T.map (a • 𝟙 (ModuleCat.of A A)) =
      algebraMap A K a • 𝟙 (T.obj (ModuleCat.of A A)))
    (g : V ⟶ W) (hg : ∀ v : V, (1 : K) ⊗ₜ[A] g.hom v = 0) : T.map g = 0 := by
  obtain ⟨n, s, p, hsp⟩ := exists_dual_basis V
  obtain ⟨m, t, q, htq⟩ := exists_dual_basis W
  have h₁ (i : Fin n) (j : Fin m) : T.map (p i ≫ g ≫ t j) = 0 := by
    have h : p i ≫ g ≫ t j = (t j).hom (g.hom ((p i).hom (1 : A))) • 𝟙 (ModuleCat.of A A) := by
      ext
      simp
    rw [h, hT, algebraMap_eq_zero_of_tmul_eq_zero (hg _), zero_smul]
  have h₂ : g = ∑ i, ∑ j, s i ≫ (p i ≫ g ≫ t j) ≫ q j := by
    simp only [Category.assoc, ← Preadditive.comp_sum, htq, Category.comp_id]
    simp only [← Category.assoc, ← Preadditive.sum_comp, hsp, Category.id_comp]
  rw [h₂, T.map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [T.map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [T.map_comp, T.map_comp, h₁, zero_comp, comp_zero]

/-- The image of a linear map to a finite projective module that vanishes after base change to a
field is contained in the product of the module with the kernel of the map to the field. -/
private theorem range_le_ker_smul_top {V : Type*} [AddCommGroup V] [Module A V] (g : V →ₗ[A] W)
    (hg : ∀ v : V, (1 : K) ⊗ₜ[A] g v = 0) :
    LinearMap.range g ≤ RingHom.ker (algebraMap A K) • (⊤ : Submodule A W) := by
  obtain ⟨m, t, q, htq⟩ := exists_dual_basis W
  rintro _ ⟨v, rfl⟩
  have h : g v = ∑ j, (t j).hom (g v) • (q j).hom (1 : A) := by
    have := congrArg (fun f => f.hom (g v)) htq
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_id, LinearMap.id_apply] at this
    conv_lhs => rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul
    (algebraMap_eq_zero_of_tmul_eq_zero (hg v) _) Submodule.mem_top

variable (hK : ∀ y : K, ∃ s a : A, algebraMap A K s ≠ 0 ∧ algebraMap A K s * y = algebraMap A K a)

include hK in
private theorem exists_smul_eq_tmul {W : Type*} [AddCommGroup W] [Module A W] (z : K ⊗[A] W) :
    ∃ (s : A) (w : W), algebraMap A K s ≠ 0 ∧ algebraMap A K s • z = (1 : K) ⊗ₜ[A] w := by
  induction z using TensorProduct.inductionOn with
  | tmul y w =>
    obtain ⟨s, a, hs, ha⟩ := hK y
    refine ⟨s, a • w, hs, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, ha, ← TensorProduct.smul_tmul, Algebra.smul_def,
      mul_one]
  | add z z' h h' =>
    obtain ⟨s, w, hs, hw⟩ := h
    obtain ⟨s', w', hs', hw'⟩ := h'
    refine ⟨s * s', s' • w + s • w', by simp [hs, hs'], ?_⟩
    rw [map_mul, smul_add, TensorProduct.tmul_add, mul_comm, mul_smul, hw, mul_comm, mul_smul, hw']
    simp [TensorProduct.tmul_smul]

/-- Finitely many conditions on elements of `A` that are stable under multiplication have a common
solution with nonzero image in a field if each of them does. -/
private theorem exists_common_denominator {I : Type*} (S : Finset I) (Q : I → A → Prop)
    (hQ : ∀ i a b, Q i a → Q i (b * a)) (h : ∀ i ∈ S, ∃ a, algebraMap A K a ≠ 0 ∧ Q i a) :
    ∃ a, algebraMap A K a ≠ 0 ∧ ∀ i ∈ S, Q i a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert i S _ ih =>
    obtain ⟨a, ha, ha'⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨b, hb, hb'⟩ := h i (Finset.mem_insert_self _ _)
    refine ⟨a * b, by simp [ha, hb], fun j hj => ?_⟩
    obtain rfl | hj := Finset.mem_insert.1 hj
    · exact hQ _ _ _ hb'
    · rw [mul_comm]
      exact hQ _ _ _ (ha' j hj)

variable (V) in
include hK in
/-- A linear map from the base change to a field of a finite projective module to the base change of
a module comes, up to multiplication by a nonzero scalar, from a linear map. -/
private theorem exists_linearMap_tmul_eq {W : Type*} [AddCommGroup W] [Module A W]
    (f : K ⊗[A] V →ₗ[K] K ⊗[A] W) :
    ∃ (s : A) (g : V →ₗ[A] W), algebraMap A K s ≠ 0 ∧
      ∀ v, (1 : K) ⊗ₜ[A] g v = algebraMap A K s • f (1 ⊗ₜ v) := by
  obtain ⟨n, s, p, hsp⟩ := exists_dual_basis V
  obtain ⟨a, ha, ha'⟩ := exists_common_denominator (K := K) (Finset.univ : Finset (Fin n))
    (fun i a => ∃ w : W, algebraMap A K a • f (1 ⊗ₜ (p i).hom (1 : A)) = (1 : K) ⊗ₜ[A] w)
    (fun i a b ⟨w, hw⟩ => ⟨b • w, by
      rw [map_mul, mul_smul, hw, TensorProduct.tmul_smul, algebraMap_smul]⟩)
    (fun i _ => (exists_smul_eq_tmul hK (f (1 ⊗ₜ (p i).hom (1 : A)))).imp
      fun a ⟨w, h₁, h₂⟩ => ⟨h₁, w, h₂⟩)
  choose w hw using fun i => ha' i (Finset.mem_univ i)
  refine ⟨a, ∑ i, (s i).hom.smulRight (w i), ha, fun v => ?_⟩
  have hv : v = ∑ i, (s i).hom v • (p i).hom (1 : A) := by
    have := congrArg (fun f => f.hom v) hsp
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_id, LinearMap.id_apply] at this
    conv_lhs => rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, smul_eq_mul, mul_one]
  conv_rhs => rw [hv]
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, TensorProduct.tmul_sum, map_sum,
    Finset.smul_sum, TensorProduct.tmul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : f ((s j).hom v • (1 : K) ⊗ₜ[A] (p j).hom (1 : A)) =
      (s j).hom v • f ((1 : K) ⊗ₜ[A] (p j).hom (1 : A)) := (f.restrictScalars A).map_smul _ _
  rw [← hw j, h, smul_comm]

/-- Every linear map of vector spaces has a generalised inverse. -/
private theorem exists_comp_comp_eq {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (f : V →ₗ[K] W) : ∃ g : W →ₗ[K] V, ∀ v, f (g (f v)) = f v := by
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := r.exists_extend
  refine ⟨g, fun v => ?_⟩
  have h₁ : g (f v) = r (f.rangeRestrict v) := LinearMap.congr_fun hg (f.rangeRestrict v)
  have h₂ := congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict v))
  rw [h₁]
  exact h₂

end field

section complex

open TensorProduct

variable {K : Type u} [Field K] [Algebra A K] {P : CochainComplex (ModuleCat.{u} A) ℤ}

variable (K P) in
-- The base change `K ⊗[A] P` of a cochain complex `P` of `A`-modules to a field `K` is exact in
-- degree `i`: every element of `K ⊗[A] P.X i` that the differential sends to zero is the image
-- under the differential of an element of `K ⊗[A] P.X (i - 1)`.
@[expose] def IsExactAt (i : ℤ) : Prop :=
  ∀ z : K ⊗[A] P.X i, (P.d i (i + 1)).hom.baseChange K z = 0 →
    ∃ y : K ⊗[A] P.X (i - 1), (P.d (i - 1) i).hom.baseChange K y = z

/-- A contraction of the base change of a complex of modules to a field in the degrees where it is
exact. -/
private theorem exists_contraction : ∃ h : ∀ i j : ℤ, K ⊗[A] P.X i →ₗ[K] K ⊗[A] P.X j,
    ∀ i, IsExactAt K P i → ∀ z, (P.d (i - 1) i).hom.baseChange K (h i (i - 1) z) +
      h (i + 1) i ((P.d i (i + 1)).hom.baseChange K z) = z := by
  choose σ hσ using fun i j : ℤ => exists_comp_comp_eq ((P.d j i).hom.baseChange K)
  refine ⟨fun i j => σ i j ∘ₗ (LinearMap.id - σ (i + 1) i ∘ₗ (P.d i (i + 1)).hom.baseChange K),
    fun i hi z => ?_⟩
  have hdd : (P.d (i + 1) (i + 1 + 1)).hom.baseChange K ((P.d i (i + 1)).hom.baseChange K z) =
      0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, P.d_comp_d]
    simp
  obtain ⟨y, hy⟩ := hi (z - σ (i + 1) i ((P.d i (i + 1)).hom.baseChange K z)) (by
    rw [map_sub, hσ, sub_self])
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hdd, map_zero, sub_zero]
  rw [← hy, hσ, hy, sub_add_cancel]

/-- A polynomial in an endomorphism of a complex that is homotopic to multiplication by a scalar is
homotopic to multiplication by the value of the polynomial at the scalar. -/
private theorem exists_aeval_endomorphism {φ : P ⟶ P} {s : A} (h : Homotopy φ (s • 𝟙 P))
    (q : Polynomial A) : ∃ ψ : P ⟶ P,
      (∀ i, (ψ.f i).hom = Polynomial.aeval (R := A) (A := Module.End A (P.X i)) (φ.f i).hom q) ∧
        Nonempty (Homotopy ψ (q.eval s • 𝟙 P)) := by
  induction q using Polynomial.induction_on with
  | C a =>
    refine ⟨a • 𝟙 P, fun i => ?_, ⟨Homotopy.ofEq (by simp)⟩⟩
    rw [Polynomial.aeval_C, Module.algebraMap_end_eq_smul_id]
    rfl
  | add q r hq hr =>
    obtain ⟨ψ, h₁, ⟨h₂⟩⟩ := hq
    obtain ⟨ψ', h₁', ⟨h₂'⟩⟩ := hr
    refine ⟨ψ + ψ', fun i => ?_, ⟨(h₂.add h₂').trans (Homotopy.ofEq ?_)⟩⟩
    · rw [map_add, ← h₁, ← h₁']
      rfl
    · rw [Polynomial.eval_add, add_smul]
  | monomial n a hq =>
    obtain ⟨ψ, h₁, ⟨h₂⟩⟩ := hq
    refine ⟨φ ≫ ψ, fun i => ?_, ⟨(h.comp h₂).trans (Homotopy.ofEq ?_)⟩⟩
    · rw [pow_succ, ← mul_assoc, map_mul, ← h₁, Polynomial.aeval_X]
      rfl
    · rw [pow_succ, ← mul_assoc, Polynomial.eval_mul_X, Linear.smul_comp, Category.id_comp,
        smul_smul, mul_comm]

/-- The value of a monic polynomial whose lower coefficients vanish in a field at an element with
nonzero image in the field has nonzero image in the field. -/
private theorem algebraMap_eval_ne_zero {s : A} (hs : algebraMap A K s ≠ 0) {q : Polynomial A}
    (hq : q.Monic)
    (h : ∀ k, q.coeff k ∈ RingHom.ker (algebraMap A K) ^ (q.natDegree - k)) :
    algebraMap A K (q.eval s) ≠ 0 := by
  have h₁ : q.map (algebraMap A K) = Polynomial.X ^ q.natDegree := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    split_ifs with hk
    · rw [hk, hq.coeff_natDegree, map_one]
    · obtain hk | hk := lt_or_gt_of_ne hk
      · exact Ideal.pow_le_self (by lia) (h k)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
  have h₂ : algebraMap A K (q.eval s) = (q.map (algebraMap A K)).eval (algebraMap A K s) := by
    rw [Polynomial.eval_map_apply]
  rw [h₂, h₁, Polynomial.eval_pow, Polynomial.eval_X]
  exact pow_ne_zero _ hs

/-- The residue field of a prime ideal is generated by fractions. -/
private theorem residueField_exists_fraction (p : Ideal A) [p.IsPrime] (y : p.ResidueField) :
    ∃ s a : A, algebraMap A p.ResidueField s ≠ 0 ∧
      algebraMap A p.ResidueField s * y = algebraMap A p.ResidueField a := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ p) y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hs' : algebraMap A p.ResidueField s ≠ 0 := by
    rw [Ne, Ideal.algebraMap_residueField_eq_zero, ← Ideal.Quotient.eq_zero_iff_mem]
    exact nonZeroDivisors.ne_zero hs
  exact ⟨s, a, hs', mul_div_cancel₀ _ hs'⟩

variable (P) in
-- Let `P` be a complex of finite projective modules over a commutative ring `A`, zero outside a
-- finite set of degrees, and let `p` be a prime ideal such that the base change of `P` to the
-- residue field of `p` is exact away from one degree `d`. Then there are an element `s` of `A`
-- outside `p` and an endomorphism of `P` that is homotopic to multiplication by `s` and is zero
-- away from degree `d`.
theorem exists_concentrated_endomorphism [∀ i, Module.Finite A (P.X i)]
    [∀ i, Module.Projective A (P.X i)] (p : Ideal A) [p.IsPrime]
    (S : Finset ℤ) (hS : ∀ i ∉ S, IsZero (P.X i)) (d : ℤ)
    (hd : ∀ i, i ≠ d → IsExactAt p.ResidueField P i) :
    ∃ (s : A) (ψ : P ⟶ P), s ∉ p ∧ Nonempty (Homotopy ψ (s • 𝟙 P)) ∧ ∀ i, i ≠ d → ψ.f i = 0 := by
  classical
  let K := p.ResidueField
  have hK := residueField_exists_fraction p
  obtain ⟨h, hh⟩ := exists_contraction (K := K) (P := P)
  obtain ⟨s₀, hs₀, hs₁⟩ := exists_common_denominator (K := K) S
    (fun i a => ∃ g : P.X i →ₗ[A] P.X (i - 1), ∀ v, (1 : K) ⊗ₜ[A] g v =
      algebraMap A K a • h i (i - 1) (1 ⊗ₜ v))
    (fun i a b ⟨g, hg⟩ => ⟨b • g, fun v => by
      rw [LinearMap.smul_apply, TensorProduct.tmul_smul, hg, map_mul, mul_smul,
        algebraMap_smul K b]⟩)
    (fun i _ => (exists_linearMap_tmul_eq (P.X i) hK (h i (i - 1))).imp
      fun a ⟨g, h₁, h₂⟩ => ⟨h₁, g, h₂⟩)
  have hs₂ : ∀ i j, j + 1 = i → ∃ g : P.X i →ₗ[A] P.X j, ∀ v, (1 : K) ⊗ₜ[A] g v =
      algebraMap A K s₀ • h i j (1 ⊗ₜ v) := by
    intro i j hij
    obtain rfl : j = i - 1 := by lia
    by_cases hi : i ∈ S
    · exact hs₁ i hi
    · have := ModuleCat.subsingleton_of_isZero (hS i hi)
      exact ⟨0, fun v => by rw [Subsingleton.elim v 0]; simp⟩
  choose g hg using hs₂
  let φ : P ⟶ P := s₀ • 𝟙 P +
    Homotopy.nullHomotopicMap' (fun i j hij => -ModuleCat.ofHom (g i j hij))
  have hφ : Homotopy φ (s₀ • 𝟙 P) :=
    ((Homotopy.refl _).add (Homotopy.nullHomotopy' _)).trans (Homotopy.ofEq (add_zero _))
  have hφ₀ (i : ℤ) (hi : i ≠ d) (v : P.X i) : (1 : K) ⊗ₜ[A] (φ.f i).hom v = 0 := by
    have h₁ : (φ.f i).hom v = s₀ • v - ((P.d (i - 1) i).hom (g i (i - 1) (by lia) v) +
        g (i + 1) i rfl ((P.d i (i + 1)).hom v)) := by
      have h₂ : φ.f i = s₀ • 𝟙 _ + (P.d i (i + 1) ≫ (-ModuleCat.ofHom (g (i + 1) i rfl)) +
          (-ModuleCat.ofHom (g i (i - 1) (by lia))) ≫ P.d (i - 1) i) := by
        rw [HomologicalComplex.add_f_apply, HomologicalComplex.smul_f_apply,
          HomologicalComplex.id_f, Homotopy.nullHomotopicMap'_f (k₂ := i - 1) (k₀ := i + 1)
            (by simp) (by simp)]
      rw [h₂]
      simp
      abel
    have h₂ := hh i (hd i hi) (1 ⊗ₜ v)
    rw [LinearMap.baseChange_tmul] at h₂
    rw [h₁, TensorProduct.tmul_sub, TensorProduct.tmul_add, hg, ← LinearMap.baseChange_tmul, hg,
      map_smul, ← smul_add, h₂, TensorProduct.tmul_smul, algebraMap_smul, sub_self]
  choose! q hq₁ hq₂ hq₃ hq₄ using fun i (hi : i ≠ d) =>
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero A
      (M := P.X i) (φ.f i).hom (RingHom.ker (algebraMap A K))
        (range_le_ker_smul_top (φ.f i).hom (hφ₀ i hi))
  obtain ⟨ψ, h₁, h₂⟩ := exists_aeval_endomorphism hφ (∏ i ∈ S.erase d, q i)
  refine ⟨_, ψ, ?_, h₂, fun i hi => ?_⟩
  · rw [← Ideal.algebraMap_residueField_eq_zero, ← ne_eq, Polynomial.eval_prod, map_prod,
      Finset.prod_ne_zero_iff]
    exact fun i hi => algebraMap_eval_ne_zero hs₀ (hq₁ i (Finset.ne_of_mem_erase hi))
      (hq₃ i (Finset.ne_of_mem_erase hi))
  · by_cases hi' : i ∈ S
    · apply ModuleCat.hom_ext
      rw [h₁, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hi, hi'⟩), map_mul, hq₄ i hi,
        zero_mul]
      rfl
    · exact (hS i hi').eq_of_src _ _

/-- In a degree where the base change to a field of a complex of finite projective modules is not
exact, the coordinate ring splits off, up to a scalar with nonzero image in the field, in a way that
is compatible with the differentials after base change to the field. -/
private theorem exists_splitting_of_not_isExactAt [∀ i, Module.Finite A (P.X i)]
    [∀ i, Module.Projective A (P.X i)]
    (hK : ∀ y : K, ∃ s a : A, algebraMap A K s ≠ 0 ∧ algebraMap A K s * y = algebraMap A K a)
    {i : ℤ} (hi : ¬ IsExactAt K P i) :
    ∃ (x : ModuleCat.of A A ⟶ P.X i) (l : P.X i ⟶ ModuleCat.of A A) (c : A),
      algebraMap A K c ≠ 0 ∧ x ≫ l = c • 𝟙 _ ∧
        (∀ j v, (1 : K) ⊗ₜ[A] (x ≫ P.d i j).hom v = 0) ∧
          ∀ j v, (1 : K) ⊗ₜ[A] (P.d j i ≫ l).hom v = 0 := by
  simp only [IsExactAt, not_forall, not_exists] at hi
  obtain ⟨z, hz, hz'⟩ := hi
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem
    (p := LinearMap.range ((P.d (i - 1) i).hom.baseChange K)) (v := z) (fun ⟨y, hy⟩ => hz' y hy)
  let e := Algebra.TensorProduct.rid A K K
  have he (a : A) : e ((1 : K) ⊗ₜ[A] a) = algebraMap A K a := by
    simp [e, Algebra.smul_def]
  obtain ⟨s, w, hs, hw⟩ := exists_smul_eq_tmul hK z
  obtain ⟨s', g, hs', hg⟩ := exists_linearMap_tmul_eq (P.X i) hK (e.symm.toLinearMap ∘ₗ f)
  have hd {j k : ℤ} (hjk : j + 1 ≠ k) (v : P.X j) : (P.d j k).hom v = 0 := by
    rw [P.shape j k (by simpa using hjk)]
    rfl
  refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton A _ w), ModuleCat.ofHom g, g w, ?_, ?_, ?_, ?_⟩
  · have h : algebraMap A K (g w) = algebraMap A K s' * (algebraMap A K s * f z) := by
      rw [← he, hg, map_smul, ← hw, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact congrArg (fun y => algebraMap A K s' * (algebraMap A K s * y))
        (e.apply_symm_apply (f z))
    rw [h]
    exact mul_ne_zero hs' (mul_ne_zero hs hf)
  · ext
    simp
  · intro j v
    have h : (1 : K) ⊗ₜ[A] (P.d i j).hom w = 0 := by
      by_cases hj : i + 1 = j
      · subst hj
        rw [← LinearMap.baseChange_tmul, ← hw, map_smul, hz, smul_zero]
      · rw [hd hj, TensorProduct.tmul_zero]
    have h' : (ModuleCat.ofHom (LinearMap.toSpanSingleton A (P.X i) w) ≫ P.d i j).hom v =
        (show A from v) • (P.d i j).hom w := by
      simp
    rw [h', TensorProduct.tmul_smul, h, smul_zero]
  · intro j v
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, hg]
    by_cases hj : j + 1 = i
    · obtain rfl : j = i - 1 := by lia
      have h : f ((1 : K) ⊗ₜ[A] (P.d (i - 1) i).hom v) = 0 :=
        hf' ⟨(1 : K) ⊗ₜ[A] v, LinearMap.baseChange_tmul _ _ _⟩
      rw [LinearMap.comp_apply, h, map_zero, smul_zero]
    · rw [hd hj, TensorProduct.tmul_zero, map_zero, smul_zero]

end complex

section derived

open DerivedCategory

variable {P : CochainComplex (ModuleCat.{u} A) ℤ} [∀ i, Module.Finite A (P.X i)]
  [∀ i, Module.Projective A (P.X i)]

variable (P) in
-- Let `P` be a complex of finite projective modules over a commutative ring `A`, and let `p` be a
-- prime ideal of `A` with residue field `K`. Let `T` be an additive functor from `A`-modules to a
-- `K`-linear abelian category such that `T` sends multiplication by an element `a` of `A` on the
-- coordinate ring to multiplication by the class of `a`, and such that `T.obj A` is not zero. If
-- the image of `P` under `T` has no negative self-extensions, then the base change of `P` to `K` is
-- exact away from one degree.
theorem exists_isExactAt_of_subsingleton (p : Ideal A) [p.IsPrime]
    {M : Type v} [Category.{w} M] [Abelian M] [HasDerivedCategory.{t} M] [Linear p.ResidueField M]
    (T : ModuleCat.{u} A ⥤ M) [T.Additive]
    (hT : ∀ a : A, T.map (a • 𝟙 (ModuleCat.of A A)) =
      algebraMap A p.ResidueField a • 𝟙 (T.obj (ModuleCat.of A A)))
    (hT₀ : ¬ IsZero (T.obj (ModuleCat.of A A)))
    (hP : ∀ i : ℤ, i < 0 → Subsingleton
      (Q.obj ((T.mapHomologicalComplex (.up ℤ)).obj P) ⟶
        (Q.obj ((T.mapHomologicalComplex (.up ℤ)).obj P))⟦i⟧)) :
    ∃ d : ℤ, ∀ i, i ≠ d → IsExactAt p.ResidueField P i := by
  have hK := residueField_exists_fraction p
  have h (s t : ℤ) (hst : s < t) (hs : ¬ IsExactAt p.ResidueField P s) :
      IsExactAt p.ResidueField P t := by
    by_contra ht
    obtain ⟨x, l, c, hc, hxl, hx, hl⟩ := exists_splitting_of_not_isExactAt hK ht
    obtain ⟨x', l', c', hc', hxl', hx', hl'⟩ := exists_splitting_of_not_isExactAt hK hs
    refine hT₀ (isZero_of_subsingleton_shift (K := p.ResidueField)
      (X := (T.mapHomologicalComplex (.up ℤ)).obj P) (E := T.obj (ModuleCat.of A A))
      (s := s) (t := t) (T.map x) (fun j => ?_) (T.map l) (fun j => ?_)
      (T.map x') (fun j => ?_) (T.map l') (fun j => ?_) hc hc' ?_ ?_ (hP _ (by lia)))
    · exact (T.map_comp _ _).symm.trans (map_eq_zero_of_tmul_eq_zero T hT _ (hx j))
    · exact (T.map_comp _ _).symm.trans (map_eq_zero_of_tmul_eq_zero T hT _ (hl j))
    · exact (T.map_comp _ _).symm.trans (map_eq_zero_of_tmul_eq_zero T hT _ (hx' j))
    · exact (T.map_comp _ _).symm.trans (map_eq_zero_of_tmul_eq_zero T hT _ (hl' j))
    · rw [← T.map_comp, hxl, hT]
    · rw [← T.map_comp, hxl', hT]
  by_contra! hd
  obtain ⟨i, _, hi⟩ := hd 0
  obtain ⟨j, hij, hj⟩ := hd i
  obtain hij | hij := lt_or_gt_of_ne hij
  · exact hi (h j i hij hj)
  · exact hj (h i j hij hi)

-- Let `P` be a complex of finite projective modules over a commutative ring `A`, zero outside a
-- finite set of degrees, and let `f : A →+* B` be a homomorphism of commutative rings. Let `T` be
-- an additive functor from `A`-modules to a `B`-linear abelian category that sends multiplication
-- by an element `a` of `A` on the coordinate ring to multiplication by `f a`. Assume that for every
-- prime ideal `q` of `B` the base change of `P` to the residue field of the inverse image of `q` in
-- `A` is exact away from one degree. Then the image of `P` under `T` has no negative
-- self-extensions.
theorem subsingleton_of_forall_residueField {B : Type u} [CommRing B] (f : A →+* B)
    {M : Type v} [Category.{w} M] [Abelian M] [HasDerivedCategory.{t} M] [Linear B M]
    (T : ModuleCat.{u} A ⥤ M) [T.Additive]
    (hT : ∀ a : A, T.map (a • 𝟙 (ModuleCat.of A A)) = f a • 𝟙 (T.obj (ModuleCat.of A A)))
    (S : Finset ℤ) (hS : ∀ i ∉ S, IsZero (P.X i))
    (hP : ∀ (q : Ideal B) [q.IsPrime], ∃ d : ℤ, ∀ i, i ≠ d →
      IsExactAt (q.comap f).ResidueField P i)
    (i : ℤ) (hi : i < 0) : Subsingleton (Q.obj ((T.mapHomologicalComplex (.up ℤ)).obj P) ⟶
      (Q.obj ((T.mapHomologicalComplex (.up ℤ)).obj P))⟦i⟧) := by
  refine subsingleton_of_forall_eq 0 fun u => ?_
  let X := (T.mapHomologicalComplex (.up ℤ)).obj P
  have h : ∀ q : Ideal B, q.IsPrime → ∃ b ∉ q, b • u = 0 := by
    intro q _
    obtain ⟨d, hd⟩ := hP q
    obtain ⟨s, ψ, hs, ⟨hψ⟩, hψ₀⟩ := exists_concentrated_endomorphism P (q.comap f) S hS d hd
    refine ⟨f s * f s, fun hsq => ?_, ?_⟩
    · exact (Ideal.IsPrime.mem_or_mem ‹_› hsq).elim hs hs
    · let ψ' := (T.mapHomologicalComplex (.up ℤ)).map ψ
      have h₁ := map_comp_comp_shift_map_eq_zero ψ' d
        (fun j hj => (congrArg T.map (hψ₀ j hj)).trans (T.map_zero _ _)) hi u
      have h₂ : (T.mapHomologicalComplex (.up ℤ)).map (s • 𝟙 P) = f s • 𝟙 X := by
        ext j
        exact (map_smul_of_finite_projective T f hT s (𝟙 (P.X j))).trans
          (congrArg (f s • ·) (T.map_id _))
      have h₃ : Q.map ψ' = f s • 𝟙 (Q.obj X) := by
        have h₄ : Q.map ψ' = Q.map ((T.mapHomologicalComplex (.up ℤ)).map (s • 𝟙 P)) :=
          Q_map_eq_of_homotopy (C := M) (K := X) (L := X) (T.mapHomotopy hψ)
        rw [h₄, h₂, Functor.map_smul, CategoryTheory.Functor.map_id]
      have h₄ : (Q.map ψ')⟦i⟧' = f s • 𝟙 ((Q.obj X)⟦i⟧) := by
        rw [h₃, Functor.map_smul, CategoryTheory.Functor.map_id]
      rw [h₄, h₃, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Category.id_comp,
        Category.comp_id, smul_smul] at h₁
      exact h₁
  let I : Ideal B := LinearMap.ker (LinearMap.toSpanSingleton B _ u)
  have hI : I = ⊤ := by
    by_contra hI
    obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal hI
    obtain ⟨b, hb, hb'⟩ := h m hm.isPrime
    exact hb (hIm hb')
  have h₁ : (1 : B) ∈ I := hI ▸ Submodule.mem_top
  simpa [I] using h₁

end derived

end MathlibExt.Algebra.Homology.PerfectComplexConcentration
