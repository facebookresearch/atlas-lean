/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.ActionNaturality
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Equivariant coefficient equivalences on Hochschild homology

An actual coefficient equivalence commuting with the two algebra actions has an
inverse with the same compatibility. Its two original maps induce inverse raw homology
maps in every degree. If the equivalence intertwines an external coefficient action,
the resulting equivalence is linear over that ring. No homology isomorphism is an input.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v w w' s

namespace ModuleCat.Algebra.Hochschild

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {N : Type w'} [AddCommGroup N] [Module k N]
  [Module A N] [Module Aᵐᵒᵖ N] [SMulCommClass A Aᵐᵒᵖ N]
  [SMulCommClass k A N] [SMulCommClass k Aᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N]
  (e : M ≃ₗ[k] N)
  (hl : ∀ (a : A) (m : M), e (a • m) = a • e m)
  (hr : ∀ (a : A) (m : M), e (MulOpposite.op a • m) = MulOpposite.op a • e m)

include hl in
/-- The inverse coefficient equivalence preserves the original left algebra action. -/
theorem coefficientEquiv_inverse_left (a : A) (x : N) : e.symm (a • x) = a • e.symm x := by
  apply e.injective
  rw [e.apply_symm_apply, hl, e.apply_symm_apply]

include hr in
/-- The inverse coefficient equivalence preserves the original right algebra action. -/
theorem coefficientEquiv_inverse_right (a : A) (x : N) :
    e.symm (MulOpposite.op a • x) = MulOpposite.op a • e.symm x := by
  apply e.injective
  rw [e.apply_symm_apply, hr, e.apply_symm_apply]

/-- The two actual coefficient maps induce inverse raw homology maps in every degree. -/
theorem rawHomologyLinearMap_equiv_inverse (n : ℕ) :
    (rawHomologyLinearMap (NonUnitalAlgHom.id k A) e.toLinearMap hl hr n).comp
        (rawHomologyLinearMap (NonUnitalAlgHom.id k A) e.symm.toLinearMap
          (coefficientEquiv_inverse_left e hl) (coefficientEquiv_inverse_right e hr) n) =
        LinearMap.id ∧
      (rawHomologyLinearMap (NonUnitalAlgHom.id k A) e.symm.toLinearMap
          (coefficientEquiv_inverse_left e hl) (coefficientEquiv_inverse_right e hr) n).comp
        (rawHomologyLinearMap (NonUnitalAlgHom.id k A) e.toLinearMap hl hr n) =
          LinearMap.id := by
  have hid : (NonUnitalAlgHom.id k A).comp (NonUnitalAlgHom.id k A) =
      NonUnitalAlgHom.id k A := by ext a; rfl
  constructor
  · have h := rawHomologyLinearMap_comp (NonUnitalAlgHom.id k A)
      (NonUnitalAlgHom.id k A) e.symm.toLinearMap e.toLinearMap
      (coefficientEquiv_inverse_left e hl) (coefficientEquiv_inverse_right e hr) hl hr n
    have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext x
      exact e.apply_symm_apply x
    apply h.trans
    calc
      _ = rawHomologyLinearMap (NonUnitalAlgHom.id k A)
          (LinearMap.id : N →ₗ[k] N) (fun _ _ => rfl) (fun _ _ => rfl) n := by
        apply rawHomologyLinearMap_congr_coefficients
        exact he
      _ = LinearMap.id := by simp only [rawHomologyLinearMap_id]
  · have h := rawHomologyLinearMap_comp (NonUnitalAlgHom.id k A)
      (NonUnitalAlgHom.id k A) e.toLinearMap e.symm.toLinearMap
      hl hr (coefficientEquiv_inverse_left e hl) (coefficientEquiv_inverse_right e hr) n
    have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      ext x
      exact e.symm_apply_apply x
    apply h.trans
    calc
      _ = rawHomologyLinearMap (NonUnitalAlgHom.id k A)
          (LinearMap.id : M →ₗ[k] M) (fun _ _ => rfl) (fun _ _ => rfl) n := by
        apply rawHomologyLinearMap_congr_coefficients
        exact he
      _ = LinearMap.id := by simp only [rawHomologyLinearMap_id]

variable {S : Type s} [Semiring S]
  (ρM : S →+* Module.End k M) (ρN : S →+* Module.End k N)
  (hlM : ∀ (s : S) (a : A) (m : M), ρM s (a • m) = a • ρM s m)
  (hrM : ∀ (s : S) (a : A) (m : M), ρM s (MulOpposite.op a • m) = MulOpposite.op a • ρM s m)
  (hlN : ∀ (s : S) (a : A) (x : N), ρN s (a • x) = a • ρN s x)
  (hrN : ∀ (s : S) (a : A) (x : N), ρN s (MulOpposite.op a • x) = MulOpposite.op a • ρN s x)
  (hρ : ∀ (s : S) (m : M), e (ρM s m) = ρN s (e m))

include hρ in
/-- The inverse coefficient equivalence intertwines the original external ring action. -/
theorem coefficientEquiv_inverse_action (s : S) (x : N) :
    e.symm (ρN s x) = ρM s (e.symm x) := by
  apply e.injective
  rw [e.apply_symm_apply, hρ, e.apply_symm_apply]

/-- The coefficient equivalence induces an equivalence over the commuting external ring. -/
def coefficientLinearHomologyEquiv (n : ℕ) :
    letI := coefficientHomologyModule ρM hlM hrM n
    letI := coefficientHomologyModule ρN hlN hrN n
    homology k A M n ≃ₗ[S] homology k A N n := by
  letI := coefficientHomologyModule ρM hlM hrM n
  letI := coefficientHomologyModule ρN hlN hrN n
  let f := coefficientLinearHomologyMap ρM ρN hlM hrM hlN hrN
    (NonUnitalAlgHom.id k A) e.toLinearMap hl hr hρ n
  let g := coefficientLinearHomologyMap ρN ρM hlN hrN hlM hrM
    (NonUnitalAlgHom.id k A) e.symm.toLinearMap
    (coefficientEquiv_inverse_left e hl) (coefficientEquiv_inverse_right e hr)
    (coefficientEquiv_inverse_action e ρM ρN hρ) n
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · apply LinearMap.ext
    intro x
    change rawHomologyLinearMap (NonUnitalAlgHom.id k A) e.toLinearMap hl hr n
      (rawHomologyLinearMap (NonUnitalAlgHom.id k A) e.symm.toLinearMap
        (coefficientEquiv_inverse_left e hl) (coefficientEquiv_inverse_right e hr) n x) = x
    exact LinearMap.congr_fun (rawHomologyLinearMap_equiv_inverse e hl hr n).1 x
  · apply LinearMap.ext
    intro x
    change rawHomologyLinearMap (NonUnitalAlgHom.id k A) e.symm.toLinearMap
      (coefficientEquiv_inverse_left e hl) (coefficientEquiv_inverse_right e hr) n
      (rawHomologyLinearMap (NonUnitalAlgHom.id k A) e.toLinearMap hl hr n x) = x
    exact LinearMap.congr_fun (rawHomologyLinearMap_equiv_inverse e hl hr n).2 x

/-- The equivariant equivalence retains the original coefficient map on homology. -/
@[simp]
theorem coefficientLinearHomologyEquiv_apply (n : ℕ) (x : homology k A M n) :
    coefficientLinearHomologyEquiv e hl hr ρM ρN hlM hrM hlN hrN hρ n x =
      rawHomologyLinearMap (NonUnitalAlgHom.id k A) e.toLinearMap hl hr n x := rfl

/-- The inverse equivalence is the actual inverse coefficient map on homology. -/
@[simp]
theorem coefficientLinearHomologyEquiv_symm_apply (n : ℕ) (x : homology k A N n) :
    (coefficientLinearHomologyEquiv e hl hr ρM ρN hlM hrM hlN hrN hρ n).symm x =
      rawHomologyLinearMap (NonUnitalAlgHom.id k A) e.symm.toLinearMap
        (coefficientEquiv_inverse_left e hl) (coefficientEquiv_inverse_right e hr) n x := rfl

end ModuleCat.Algebra.Hochschild
