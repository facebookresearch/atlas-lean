/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Affine descent of permutation coordinates

Let `B` be a commutative `A`-algebra, `H` a finite group, and `r : H →* Equiv.Perm (Fin n)`.
Suppose the `A`-linear translations satisfy `τ t (τ h b) = τ (h * t) b` and a `B`-linear
isomorphism `B ⊗[A] B ≃ₗ[B] (H → B)` sends `a ⊗ b` to `h ↦ a * τ h b`. If `B` is flat over
`A`, the invariant tuples become free of rank `n` over `B`. If `A` is Noetherian and `B` is
faithfully flat over `A`, the invariant module is finite projective of rank `n` over `A`.
-/

set_option autoImplicit false
noncomputable section

namespace MotivicPermutationDescent.Affine
open TensorProduct
open scoped TensorProduct

variable {A B H : Type} [CommRing A] [CommRing B] [Algebra A B] [Group H] [Fintype H]
  {n : ℕ} (τ : H → B →ₗ[A] B) (r : H →* Equiv.Perm (Fin n))

/-- Translate a tuple of coefficients component by component. -/
@[expose] public def sourceMap : (Fin n → B) →ₗ[A] (H × Fin n → B) :=
  LinearMap.pi fun ⟨h, j⟩ ↦ τ h ∘ₗ LinearMap.proj j

/-- Reindex a tuple by the inverse permutations on the finite fiber. -/
@[expose] public def indexMap : (Fin n → B) →ₗ[A] (H × Fin n → B) :=
  LinearMap.pi fun ⟨h, j⟩ ↦ LinearMap.proj ((r h).symm j)

/-- The equalizer imposing the action on coefficients and the inverse permutation on indices. -/
public abbrev fixedTuples := LinearMap.eqLocus (sourceMap τ (n := n)) (indexMap (B := B)
    (A := A) r)

variable (can : B ⊗[A] B ≃ₗ[B] (H → B))

private def chart (I : Type) [Fintype I] : B ⊗[A] (I → B) ≃ₗ[B] (I → H → B) := by
  classical
  exact TensorProduct.piRight A B B (fun _ : I ↦ B) ≪≫ₗ LinearEquiv.piCongrRight fun _ ↦ can

omit [Group H] [Fintype H] in
private theorem chart_tmul {I : Type} [Fintype I] (b : B) (v : I → B) (i : I) (h : H) :
    chart can I (b ⊗ₜ[A] v) i h = can (b ⊗ₜ[A] v i) h := rfl

variable (hcan : ∀ (a b : B) (h : H), can (a ⊗ₜ[A] b) h = a * τ h b)
  (hmul : ∀ (h t : H) (b : B), τ t (τ h b) = τ (h * t) b)

include hcan hmul in
private theorem source_chart (z : B ⊗[A] (Fin n → B)) (j : Fin n) (h t : H) :
    chart can (H × Fin n) (AlgebraTensorModule.lTensor B B (sourceMap τ) z) (h, j) t =
      chart can (Fin n) z j (h * t) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a v =>
    change can (a ⊗ₜ[A] (τ h (v j))) t = can (a ⊗ₜ[A] v j) (h * t)
    rw [hcan, hcan, hmul]

private theorem index_chart (z : B ⊗[A] (Fin n → B)) (j : Fin n) (h t : H) :
    chart can (H × Fin n) (AlgebraTensorModule.lTensor B B (indexMap r) z) (h, j) t =
      chart can (Fin n) z ((r h).symm j) t := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a v => rfl

private abbrev splitLocus := LinearMap.eqLocus
  (AlgebraTensorModule.lTensor B B (sourceMap τ (n := n)))
  (AlgebraTensorModule.lTensor B B (indexMap (B := B) (A := A) r))

variable {r} in
omit [Fintype H] in
include hcan hmul in
private theorem mem_splitLocus [Finite H] {z : B ⊗[A] (Fin n → B)} : z ∈ splitLocus τ r ↔
    ∀ (j : Fin n) (h t : H), chart can (Fin n) z j (h * t) =
      chart can (Fin n) z ((r h).symm j) t := by
  let groupEnumeration := Fintype.ofFinite H
  change _ = _ ↔ _
  rw [← (chart can (H × Fin n)).injective.eq_iff]
  constructor
  · intro e j h t
    rw [← source_chart τ can hcan hmul, ← index_chart r can]
    exact congrFun (congrFun e (h, j)) t
  · intro hz
    funext ⟨h, j⟩ t
    exact (source_chart τ can hcan hmul z j h t).trans
      ((hz j h t).trans (index_chart r can z j h t).symm)

private def atOne : splitLocus τ r →ₗ[B] (Fin n → B) :=
  LinearMap.pi fun j ↦ LinearMap.proj (1 : H) ∘ₗ LinearMap.proj j ∘ₗ
    (chart can (Fin n)).toLinearMap ∘ₗ (splitLocus τ r).subtype

omit [Fintype H] in
include hcan hmul in
private theorem bijective_atOne [Finite H] : Function.Bijective (atOne τ r can) := by
  constructor
  · intro x y eqn
    apply Subtype.ext
    apply (chart can (Fin n)).injective
    funext j h
    have hx := (mem_splitLocus (r := r) (z := x.val) τ can hcan hmul).mp x.property j h 1
    have hy := (mem_splitLocus (r := r) (z := y.val) τ can hcan hmul).mp y.property j h 1
    rw [mul_one] at hx hy
    exact hx.trans ((congrFun eqn ((r h).symm j)).trans hy.symm)
  · intro v
    let s (j : Fin n) (t : H) := v ((r t).symm j)
    let z := (chart can (Fin n)).symm s
    have hz : chart can (Fin n) z = s := LinearEquiv.apply_symm_apply _ _
    have mem : z ∈ splitLocus τ r := by
      apply (mem_splitLocus (r := r) (z := z) τ can hcan hmul).mpr
      intro j h t
      rw [hz]
      simp [s, Equiv.Perm.mul_def]
    refine ⟨⟨z, mem⟩, ?_⟩
    funext j
    change chart can (Fin n) z j 1 = _
    rw [hz]
    change v ((r 1).symm j) = v j
    rw [map_one]
    rfl

/-- The scalar extension of the invariant tuples, evaluated at the identity component. -/
public def affineFrame [Module.Flat A B] :
    B ⊗[A] fixedTuples τ r ≃ₗ[B] (Fin n → B) :=
  LinearMap.tensorEqLocusEquiv B B _ _ ≪≫ₗ
    LinearEquiv.ofBijective _ (bijective_atOne τ r can hcan hmul)

/-- The affine frame multiplies each invariant coordinate by the tensor scalar. -/
public theorem affineFrame_tmul [Module.Flat A B] (hOne : ∀ b, τ 1 b = b)
    (b : B) (v : fixedTuples τ r) (j : Fin n) :
    affineFrame τ r can hcan hmul (b ⊗ₜ[A] v) j = b * v.val j := by
  change can (b ⊗ₜ[A] v.val j) 1 = _
  rw [hcan, hOne]

omit [Fintype H] in
include hcan hmul in
/-- Over a Noetherian base the invariant tuples are projective of the prescribed rank. -/
public theorem finite_projective_rank [Finite H] [Module.FaithfullyFlat A B] [IsNoetherianRing A] :
    Module.Finite A (fixedTuples τ r) ∧ Module.Projective A (fixedTuples τ r) ∧
      ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) (fixedTuples τ r) p = n := by
  let groupEnumeration := Fintype.ofFinite H
  let M := fixedTuples τ r
  let e := affineFrame τ r can hcan hmul
  have hfinB : Module.Finite B (B ⊗[A] M) := Module.Finite.of_surjective e.symm.toLinearMap
    e.symm.surjective
  have hflatB : Module.Flat B (B ⊗[A] M) := (Module.Flat.equiv_iff e).mpr inferInstance
  have hfin : Module.Finite A M := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B
  have hflat : Module.Flat A M := Module.Flat.of_flat_tensorProduct A M B
  have hfp : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  refine ⟨hfin, Module.Flat.projective_of_finitePresentation, ?_⟩
  intro p
  obtain ⟨q, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B) p
  have hnt : Nontrivial B := q.nontrivial
  change Module.rankAtStalk (R := A) M _ = n
  rw [← Module.rankAtStalk_baseChange (M := M) q, Module.rankAtStalk_eq_of_equiv e,
    Module.rankAtStalk_eq_finrank_of_free]
  exact Module.finrank_fin_fun B

end MotivicPermutationDescent.Affine
