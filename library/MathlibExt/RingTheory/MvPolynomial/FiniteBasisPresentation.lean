/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.RingTheory.Extension.Presentation.Basic

/-!
# Algebra presentations from finite bases

The multiplication table of a finite basis of a commutative algebra gives polynomial relations.
A further linear relation identifies the basis expansion of the unit with the polynomial unit.
These relations give the entire presentation over any commutative base ring. More generally,
maps out of a specified polynomial quotient are classified by the common zeros of its relations.
-/

public section

noncomputable section

namespace MvPolynomial

variable {k σ I A B D : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] [CommRing D] [Algebra k D]
variable (equations : I → MvPolynomial σ k)

/-- A tuple in a commutative `k`-algebra solves a family of polynomial equations over `k` if
all the polynomials evaluate to zero at that tuple. -/
@[expose] def IsSolution (x : σ → B) : Prop :=
  ∀ i, aeval x (equations i) = 0

/-- Applying a homomorphism of commutative `k`-algebras coordinatewise sends solutions of
polynomial equations over `k` to solutions of the same equations. -/
theorem IsSolution.map {equations : I → MvPolynomial σ k} {x : σ → B}
    (hx : IsSolution equations x) (g : B →ₐ[k] D) : IsSolution equations (g ∘ x) := by
  intro i
  change aeval (fun j ↦ g (x j)) (equations i) = 0
  rw [← comp_aeval_apply x g, hx i, map_zero]

private def solutionLift (x : σ → B) (hx : IsSolution equations x) :
    (MvPolynomial σ k ⧸ Ideal.span (Set.range equations)) →ₐ[k] B :=
  Ideal.Quotient.liftₐ _ (aeval x) (by
    have h : Ideal.span (Set.range equations) ≤ RingHom.ker (aeval x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
    exact fun _ hp ↦ h hp)

private theorem solutionLift_mk (x : σ → B) (hx : IsSolution equations x)
    (p : MvPolynomial σ k) :
    solutionLift equations x hx (Ideal.Quotient.mk _ p) = aeval x p := rfl

variable (e : (MvPolynomial σ k ⧸ Ideal.span (Set.range equations)) ≃ₐ[k] A)

private def homToSolution (f : A →ₐ[k] B) : {x : σ → B // IsSolution equations x} :=
  let F := f.comp (e.toAlgHom.comp (Ideal.Quotient.mkₐ k _))
  ⟨F ∘ X, fun i ↦ by
    rw [← aeval_unique F]
    change f (e (Ideal.Quotient.mk _ (equations i))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)),
      map_zero, map_zero]⟩

variable {equations}

/-- Given a polynomial quotient presentation of a commutative `k`-algebra `A`, unital
`k`-algebra homomorphisms from `A` to a commutative `k`-algebra `B` are equivalent to the
solutions in `B` of its defining equations. A homomorphism gives the images of the chosen
generators; the inverse evaluates polynomials at the tuple and descends through the quotient. -/
def algHomEquivOfQuotient (B : Type*) [CommRing B] [Algebra k B] :
    (A →ₐ[k] B) ≃ {x : σ → B // IsSolution equations x} where
  toFun := homToSolution equations e
  invFun x := (solutionLift equations x.1 x.2).comp e.symm.toAlgHom
  left_inv f := by
    apply AlgHom.ext
    intro a
    obtain ⟨q, rfl⟩ := e.surjective a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    let x := homToSolution equations e f
    change solutionLift equations x.1 x.2 (e.symm (e (Ideal.Quotient.mk _ p))) = _
    rw [e.symm_apply_apply, solutionLift_mk]
    exact AlgHom.congr_fun (aeval_unique _).symm p
  right_inv x := by
    apply Subtype.ext
    funext i
    change solutionLift equations x.1 x.2 (e.symm (e (Ideal.Quotient.mk _ (X i)))) = x.1 i
    rw [e.symm_apply_apply, solutionLift_mk, aeval_X]

/-- The tuple corresponding to a homomorphism assigns each variable the image of its class
under the presentation isomorphism followed by the homomorphism. -/
@[simp] theorem algHomEquivOfQuotient_apply (f : A →ₐ[k] B) (i : σ) :
    (algHomEquivOfQuotient e B f).1 i = f (e (Ideal.Quotient.mk _ (X i))) := by
  change (homToSolution equations e f).1 i = _
  rfl

/-- The homomorphism associated to a solution evaluates a presented element on any polynomial
representative at that solution. -/
@[simp] theorem algHomEquivOfQuotient_symm_apply_mk (x : {x : σ → B // IsSolution equations x})
    (p : MvPolynomial σ k) :
    (algHomEquivOfQuotient e B).symm x (e (Ideal.Quotient.mk _ p)) = aeval x.1 p := by
  change solutionLift equations x.1 x.2 (e.symm (e (Ideal.Quotient.mk _ p))) = _
  rw [e.symm_apply_apply, solutionLift_mk]

/-- The common-zero classification is natural in the target commutative `k`-algebra:
postcomposing a homomorphism acts on its solution tuple coordinatewise. -/
theorem algHomEquivOfQuotient_natural (f : A →ₐ[k] B) (g : B →ₐ[k] D) :
    algHomEquivOfQuotient e D (g.comp f) =
      ⟨g ∘ (algHomEquivOfQuotient e B f).1,
        (algHomEquivOfQuotient e B f).2.map g⟩ := by
  apply Subtype.ext
  funext i
  simp

end MvPolynomial

namespace Module.Basis

open MvPolynomial

variable {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A] [Fintype ι]
variable (b : Basis ι k A)

/-- The polynomial equations for a finite basis of a commutative `k`-algebra: the basis
expansion of `1` equals the polynomial unit, and each product of two variables equals the
linear combination given by the corresponding product's structure constants. -/
@[expose] def algebraPresentationRelations : Unit ⊕ (ι × ι) → MvPolynomial ι k
  | .inl () => 1 - ∑ j, C (b.repr 1 j) * X j
  | .inr (i, j) => X i * X j - ∑ l, C (b.repr (b i * b j) l) * X l

/-- If the vector of a finite basis at `i₀` is the algebra unit, the unit relation is
`1 - X i₀`. -/
theorem algebraPresentationRelations_unit_of_eq_one {i₀ : ι} (h : b i₀ = 1) :
    b.algebraPresentationRelations (.inl ()) = 1 - X i₀ := by
  classical
  simp [algebraPresentationRelations, ← h, Basis.repr_self, Finsupp.single_apply]

private theorem basis_isSolution : IsSolution b.algebraPresentationRelations b := by
  rintro (⟨⟩ | ⟨i, j⟩) <;>
    simp [algebraPresentationRelations, ← Algebra.smul_def, b.sum_repr]

private abbrev Quotient := MvPolynomial ι k ⧸ Ideal.span (Set.range b.algebraPresentationRelations)

private abbrev gen (i : ι) : b.Quotient := Ideal.Quotient.mk _ (X i)

private theorem aeval_gen : aeval b.gen =
    Ideal.Quotient.mkₐ k (Ideal.span (Set.range b.algebraPresentationRelations)) :=
  (aeval_unique (Ideal.Quotient.mkₐ k (Ideal.span (Set.range b.algebraPresentationRelations)))).symm

private theorem quotient_isSolution : IsSolution b.algebraPresentationRelations b.gen := by
  intro i
  rw [b.aeval_gen, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_range_self i)

private theorem aeval_linearCombination {B : Type*} [CommRing B] [Algebra k B]
    (x : ι → B) (a : A) : aeval x (∑ j, C (b.repr a j) * X j) = b.constr k x a := by
  simp [Basis.constr_apply_fintype, ← Algebra.smul_def]

private def quotientInverse : A →ₐ[k] b.Quotient :=
  AlgHom.ofLinearMap (b.constr k b.gen)
    (by
      have h := b.quotient_isSolution (.inl ())
      simp only [algebraPresentationRelations, map_sub, map_one, aeval_linearCombination,
        sub_eq_zero] at h
      exact h.symm)
    (by
      rw [LinearMap.map_mul_iff]
      apply LinearMap.ext_basis b b
      intro i j
      change b.constr k b.gen (b i * b j) = b.constr k b.gen (b i) * b.constr k b.gen (b j)
      rw [Basis.constr_basis, Basis.constr_basis]
      have h := b.quotient_isSolution (.inr (i, j))
      simp only [algebraPresentationRelations, map_sub, map_mul, aeval_X, aeval_linearCombination,
        sub_eq_zero] at h
      exact h.symm)

private theorem quotientInverse_basis (i : ι) : b.quotientInverse (b i) = b.gen i :=
  b.constr_basis k b.gen i

/-- A commutative `k`-algebra with a finite `k`-basis is isomorphic to the polynomial algebra
on that basis modulo its multiplication and unit relations. The forward map sends variables
to basis vectors; its inverse sends each element to the class of its linear basis expansion. -/
def algebraPresentationEquiv :
    (MvPolynomial ι k ⧸ Ideal.span (Set.range b.algebraPresentationRelations)) ≃ₐ[k] A := by
  let forward := solutionLift b.algebraPresentationRelations b b.basis_isSolution
  have hforward (i : ι) : forward (b.gen i) = b i := aeval_X b i
  refine AlgEquiv.ofAlgHom forward b.quotientInverse ?_ ?_
  · have h : (forward.comp b.quotientInverse).toLinearMap = LinearMap.id := by
      apply b.ext
      intro i
      change forward (b.quotientInverse (b i)) = b i
      rw [b.quotientInverse_basis, hforward]
    exact AlgHom.ext fun a ↦ LinearMap.congr_fun h a
  · apply Ideal.Quotient.algHom_ext
    rw [aeval_unique ((b.quotientInverse.comp forward).comp (Ideal.Quotient.mkₐ k _)),
      aeval_unique ((AlgHom.id k _).comp (Ideal.Quotient.mkₐ k _))]
    congr 1
    funext i
    change b.quotientInverse (forward (b.gen i)) = b.gen i
    rw [hforward, b.quotientInverse_basis]

/-- On polynomial classes, the basis presentation isomorphism is evaluation at the basis. -/
@[simp] theorem algebraPresentationEquiv_mk (p : MvPolynomial ι k) :
    b.algebraPresentationEquiv (Ideal.Quotient.mk _ p) = aeval b p :=
  solutionLift_mk b.algebraPresentationRelations b b.basis_isSolution p

/-- The inverse of the basis presentation isomorphism takes the class of the linear
polynomial with the given element's basis coordinates. -/
theorem algebraPresentationEquiv_symm_apply (a : A) :
    b.algebraPresentationEquiv.symm a = Ideal.Quotient.mk _ (∑ j, C (b.repr a j) * X j) := by
  change b.constr k b.gen a = Ideal.Quotient.mk _ _
  rw [← aeval_linearCombination, b.aeval_gen]
  rfl

/-- On an algebra presented by a finite basis, the homomorphism associated to a solution
is the linear extension of the solution's values on the basis. -/
@[simp] theorem algHomEquivOfQuotient_symm_apply {B : Type*} [CommRing B] [Algebra k B]
    (x : {x : ι → B // IsSolution b.algebraPresentationRelations x}) (a : A) :
    (algHomEquivOfQuotient b.algebraPresentationEquiv B).symm x a = b.constr k x.1 a := by
  have h := algHomEquivOfQuotient_symm_apply_mk b.algebraPresentationEquiv x
    (∑ j, C (b.repr a j) * X j)
  rw [← b.algebraPresentationEquiv_symm_apply a, AlgEquiv.apply_symm_apply,
    b.aeval_linearCombination] at h
  exact h

/-- If the vector of a finite basis at `i₀` is `1` and the augmentation kills the other
basis vectors, the augmentation of the class of `p` is `aeval (Pi.single i₀ 1) p`, its
value at the tuple that is `1` at `i₀` and `0` elsewhere. -/
theorem algebraPresentationEquiv_augmentation_mk [DecidableEq ι] {i₀ : ι} (ε : A →ₐ[k] k)
    (h₀ : b i₀ = 1) (hε : ∀ i, i ≠ i₀ → ε (b i) = 0) (p : MvPolynomial ι k) :
    ε (b.algebraPresentationEquiv (Ideal.Quotient.mk _ p)) = aeval (Pi.single i₀ (1 : k)) p := by
  rw [b.algebraPresentationEquiv_mk, comp_aeval_apply]
  have h : (fun i ↦ ε (b i)) = Pi.single i₀ (1 : k) := by
    funext i
    by_cases hi : i = i₀
    · subst i
      simp [h₀]
    · simp [hi, hε i hi]
  rw [h]

/-- The finite basis and its multiplication and unit relations form an `Algebra.Presentation`
of the commutative `k`-algebra, with relation indices `Unit ⊕ (ι × ι)`. -/
def algebraPresentation : Algebra.Presentation k A ι (Unit ⊕ (ι × ι)) where
  toGenerators := Algebra.Generators.ofSurjective b (by
    intro a
    refine ⟨∑ j, C (b.repr a j) * X j, ?_⟩
    simp [← Algebra.smul_def, b.sum_repr])
  relation := b.algebraPresentationRelations
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val]
    ext p
    change p ∈ Ideal.span (Set.range b.algebraPresentationRelations) ↔ aeval b p = 0
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← b.algebraPresentationEquiv_mk,
      ← map_zero b.algebraPresentationEquiv, b.algebraPresentationEquiv.injective.eq_iff]

end Module.Basis
