/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Block matrices of homomorphisms between finite direct sums of modules

Sending a homomorphism between finite direct sums of modules to its component
maps is a linear isomorphism; block matrices act by the usual formula,
composition is matrix multiplication, and endomorphisms of a repeated summand
form a matrix algebra.
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

open scoped BigOperators DirectSum

@[expose] public section

namespace MathlibExt.Algebra.BlockMatrixHomDirectSumWanted

private theorem component_lof_apply {A : Type*} [Ring A] {n : ℕ}
    (M : Fin n → Type*) [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)]
    (i j : Fin n) (x : M j) :
    DirectSum.component A (Fin n) M i (DirectSum.lof A (Fin n) M j x) =
      if h : j = i then h ▸ x else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [DirectSum.component.of, h]

private theorem directSum_eq_sum_lof_component {A : Type*} [Ring A] {n : ℕ}
    (M : Fin n → Type*) [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)]
    (x : ⨁ j, M j) :
    x = ∑ j : Fin n, DirectSum.lof A (Fin n) M j (DirectSum.component A (Fin n) M j x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j m =>
    rw [Finset.sum_eq_single j]
    · have := component_lof_apply (A := A) M j j m
      simp only [dite_true] at this
      change DirectSum.lof A (Fin n) M j m =
        DirectSum.lof A (Fin n) M j
          (DirectSum.component A (Fin n) M j (DirectSum.lof A (Fin n) M j m))
      rw [this]
    · intro k _ hk
      have := component_lof_apply (A := A) M k j m
      simp only [hk.symm, dite_false] at this
      change DirectSum.lof A (Fin n) M k
        (DirectSum.component A (Fin n) M k (DirectSum.lof A (Fin n) M j m)) = 0
      rw [this, map_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  | add x y ihx ihy =>
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ihx ihy

private theorem component_sum_lof {A : Type*} [Ring A] {n m : ℕ}
    (M : Fin n → Type*) (N : Fin m → Type*)
    [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)]
    (U : ∀ i j, M j →ₗ[A] N i) (x : ⨁ j, M j) (i : Fin m) :
    DirectSum.component A (Fin m) N i
      ((∑ i' : Fin m, ∑ j : Fin n,
        (DirectSum.lof A (Fin m) N i').comp
          ((U i' j).comp (DirectSum.component A (Fin n) M j))) x) =
    ∑ j : Fin n, U i j (DirectSum.component A (Fin n) M j x) := by
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [component_lof_apply, hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem blockMatrix_comp_eq {A : Type*} [Ring A] {k : ℕ}
    (L : Fin k → Type*) [∀ j, AddCommGroup (L j)] [∀ j, Module A (L j)]
    (u v : (⨁ j, L j) →ₗ[A] (⨁ j, L j)) (i l : Fin k) :
    (DirectSum.component A (Fin k) L i).comp
        ((v.comp u).comp (DirectSum.lof A (Fin k) L l)) =
      ∑ j : Fin k, ((DirectSum.component A (Fin k) L i).comp
          (v.comp (DirectSum.lof A (Fin k) L j))).comp
        ((DirectSum.component A (Fin k) L j).comp
          (u.comp (DirectSum.lof A (Fin k) L l))) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]
  have hdecomp := directSum_eq_sum_lof_component (A := A) L (u (DirectSum.lof A (Fin k) L l x))
  conv_lhs => rw [hdecomp]
  simp only [map_sum]

private noncomputable def blockMatrixEquiv {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {n m : ℕ} (M : Fin n → Type*) (N : Fin m → Type*)
    [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)] [∀ i, Module F (N i)]
    [∀ i, IsScalarTower F A (N i)] :
    ((⨁ j, M j) →ₗ[A] (⨁ i, N i)) ≃ₗ[F] (∀ i j, (M j →ₗ[A] N i)) where
  toFun u i j :=
    (DirectSum.component A (Fin m) N i).comp (u.comp (DirectSum.lof A (Fin n) M j))
  invFun U :=
    ∑ i : Fin m, ∑ j : Fin n,
      (DirectSum.lof A (Fin m) N i).comp
        ((U i j).comp (DirectSum.component A (Fin n) M j))
  map_add' u v := by
    funext i j; ext x; simp
  map_smul' c u := by
    funext i j; ext x; simp
  left_inv u := by
    refine LinearMap.ext fun x => ?_
    have hcomp : ∀ i : Fin m,
        DirectSum.component A (Fin m) N i
          ((∑ i' : Fin m, ∑ j : Fin n,
            (DirectSum.lof A (Fin m) N i').comp
              (((DirectSum.component A (Fin m) N i').comp
                (u.comp (DirectSum.lof A (Fin n) M j))).comp
                (DirectSum.component A (Fin n) M j))) x) =
        DirectSum.component A (Fin m) N i (u x) := by
      intro i
      rw [component_sum_lof]
      have hx := directSum_eq_sum_lof_component (A := A) M x
      conv_rhs => rw [hx]
      simp only [map_sum, LinearMap.comp_apply]
    have hlhs := directSum_eq_sum_lof_component (A := A) N
      ((∑ i' : Fin m, ∑ j : Fin n,
        (DirectSum.lof A (Fin m) N i').comp
          (((DirectSum.component A (Fin m) N i').comp
            (u.comp (DirectSum.lof A (Fin n) M j))).comp
            (DirectSum.component A (Fin n) M j))) x)
    have hrhs := directSum_eq_sum_lof_component (A := A) N (u x)
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (DirectSum.lof A (Fin m) N i) (hcomp i)
  right_inv U := by
    funext i j; ext x
    change DirectSum.component A (Fin m) N i
      ((∑ i' : Fin m, ∑ j' : Fin n,
        (DirectSum.lof A (Fin m) N i').comp
          ((U i' j').comp (DirectSum.component A (Fin n) M j')))
        (DirectSum.lof A (Fin n) M j x)) = U i j x
    rw [component_sum_lof, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [component_lof_apply, hj'.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

private noncomputable def endDirectSumAlgEquiv {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (p : ℕ) (M₀ : Type*) [AddCommGroup M₀] [Module A M₀] [Module F M₀]
    [IsScalarTower F A M₀] :
    Module.End A (⨁ _ : Fin p, M₀) ≃ₐ[F] Matrix (Fin p) (Fin p) (Module.End A M₀) := by
  let e : Module.End A (⨁ _ : Fin p, M₀) ≃ₗ[F] (Fin p → Fin p → Module.End A M₀) :=
    blockMatrixEquiv (F := F) (A := A) (fun _ : Fin p => M₀) (fun _ : Fin p => M₀)
  refine AlgEquiv.ofLinearEquiv e ?_ ?_
  · ext i j x
    change DirectSum.component A (Fin p) (fun _ : Fin p => M₀) i
        ((1 : Module.End A (⨁ _ : Fin p, M₀))
          (DirectSum.lof A (Fin p) (fun _ : Fin p => M₀) j x)) =
      (1 : Matrix (Fin p) (Fin p) (Module.End A M₀)) i j x
    rw [Module.End.one_eq_id, LinearMap.id_apply, component_lof_apply, Matrix.one_apply]
    by_cases h : j = i
    · subst h; simp
    · have hne : i ≠ j := Ne.symm h
      simp [h, hne]
  · intro u v
    ext i l x
    change DirectSum.component A (Fin p) (fun _ : Fin p => M₀) i
        ((u.comp v) (DirectSum.lof A (Fin p) (fun _ : Fin p => M₀) l x)) =
      (Matrix.of (e u) * Matrix.of (e v)) i l x
    rw [Matrix.mul_apply, LinearMap.sum_apply]
    have hcomp := blockMatrix_comp_eq (A := A) (fun _ : Fin p => M₀) v u i l
    have he : ∀ w a b, e w a b =
        (DirectSum.component A (Fin p) (fun _ : Fin p => M₀) a).comp
          (w.comp (DirectSum.lof A (Fin p) (fun _ : Fin p => M₀) b)) := fun _ _ _ => rfl
    simp only [Matrix.of_apply, mul_apply_eq_comp, he]
    simpa only [LinearMap.comp_apply, LinearMap.sum_apply] using
      congrArg (fun f : M₀ →ₗ[A] M₀ => f x) hcomp

/-- **Block matrices of homomorphisms between finite direct sums of modules**: let `A` be a
finite-dimensional unital algebra over a field `F`, and let `M = ⨁ j, M j` and `N = ⨁ i, N i` be
finite direct sums of left `A`-modules of finite dimension over `F` (each summand an `F`-vector
space with `IsScalarTower F A` compatibility). Sending `u : M →ₗ[A] N` to its component maps
`u_{ij} = component_i ∘ u ∘ lof_j` is an `F`-linear isomorphism
`Hom_A(M, N) ≃ₗ[F] Π i j, Hom_A(M_j, N_i)`. A block matrix `U` acts by
`(x_j) ↦ (∑ j, U i j (x_j))_i`; for one decomposition in source and target, the components of a
composite are the matrix product of the components; in particular
`End_A(M₀^{⊕ p}) ≃ₐ[F] Matrix (Fin p) (Fin p) (End_A M₀)` as `F`-algebras.

Source: J. S. Milne, *Group Theory*, version 4.01, Chapter 7, conventions on p. 101 and numbered
observation 7.34, pp. 112–113, equations (31)–(32),
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
@[nolint unusedArguments] -- `[FiniteDimensional F A]` preserves the wanted statement verbatim.
public theorem homDirectSumBlockMatrix {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] {n m : ℕ} (M : Fin n → Type*) (N : Fin m → Type*)
    [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)] [∀ j, Module F (M j)]
    [∀ j, IsScalarTower F A (M j)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)] [∀ i, Module F (N i)]
    [∀ i, IsScalarTower F A (N i)]
    [FiniteDimensional F (⨁ j, M j)] [FiniteDimensional F (⨁ i, N i)] :
    ∃ e : ((⨁ j, M j) →ₗ[A] (⨁ i, N i)) ≃ₗ[F] (Π i j, (M j →ₗ[A] N i)),
      (∀ u i j,
        e u i j = (DirectSum.component A (Fin m) N i).comp
          (u.comp (DirectSum.lof A (Fin n) M j)))
      ∧ (∀ U x i,
        (DirectSum.component A (Fin m) N i) (e.symm U x)
          = ∑ j, U i j ((DirectSum.component A (Fin n) M j) x))
      ∧ (∀ (k : ℕ) (L : Fin k → Type*) [∀ j, AddCommGroup (L j)] [∀ j, Module A (L j)]
          [∀ j, Module F (L j)] [∀ j, IsScalarTower F A (L j)]
          [FiniteDimensional F (⨁ j, L j)]
          (u v : ((⨁ j, L j) →ₗ[A] (⨁ j, L j))) (i l),
          (DirectSum.component A (Fin k) L i).comp
              ((v.comp u).comp (DirectSum.lof A (Fin k) L l))
            = ∑ j, ((DirectSum.component A (Fin k) L i).comp
                (v.comp (DirectSum.lof A (Fin k) L j))).comp
              ((DirectSum.component A (Fin k) L j).comp
                (u.comp (DirectSum.lof A (Fin k) L l))))
      ∧ (∀ (p : ℕ) (M₀ : Type*) [AddCommGroup M₀] [Module A M₀] [Module F M₀]
          [IsScalarTower F A M₀] [FiniteDimensional F M₀],
          Nonempty (Module.End A (⨁ _ : Fin p, M₀) ≃ₐ[F]
            Matrix (Fin p) (Fin p) (Module.End A M₀))) := by
  let e := blockMatrixEquiv (F := F) (A := A) M N
  refine ⟨e, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro U x i
    exact component_sum_lof M N U x i
  · intro k L _ _ _ _ _ u v i l
    exact blockMatrix_comp_eq L u v i l
  · intro p M₀ _ _ _ _ _
    exact ⟨endDirectSumAlgEquiv p M₀⟩

end MathlibExt.Algebra.BlockMatrixHomDirectSumWanted
