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

public import MathlibExt.Algebra.Homology.Hochschild.ActionRestriction

/-!
# Coherence of coefficient-linear Hochschild maps

The coefficient-linear maps have the original raw homology maps as their underlying
functions. Hence actual identities and compositions remain identities and compositions
over the coefficient ring. The same construction is independent of action-law proof
witnesses. No map square or homology comparison is assumed as data.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v v' v'' w w' w'' s

namespace ModuleCat.Algebra.Hochschild

section Identity

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {S : Type s} [Semiring S]
  (ρ : S →+* Module.End k M)
  (hl : ∀ (s : S) (a : A) (m : M), ρ s (a • m) = a • ρ s m)
  (hr : ∀ (s : S) (a : A) (m : M), ρ s (MulOpposite.op a • m) = MulOpposite.op a • ρ s m)

/-- The actual identity coefficient map is the identity over the external ring. -/
@[simp]
theorem coefficientLinearHomologyMap_id (n : ℕ) :
    letI := coefficientHomologyModule ρ hl hr n
    coefficientLinearHomologyMap ρ ρ hl hr hl hr (NonUnitalAlgHom.id k A)
        (LinearMap.id : M →ₗ[k] M) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) n = LinearMap.id := by
  letI := coefficientHomologyModule ρ hl hr n
  apply LinearMap.ext
  intro x
  change rawHomologyLinearMap (NonUnitalAlgHom.id k A) (LinearMap.id : M →ₗ[k] M)
    (fun _ _ => rfl) (fun _ _ => rfl) n x = x
  rw [rawHomologyLinearMap_id]
  rfl

end Identity

section Composition

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {B : Type v'} [Ring B] [Algebra k B]
  {C : Type v''} [Ring C] [Algebra k C]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {N : Type w'} [AddCommGroup N] [Module k N]
  [Module B N] [Module Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]
  [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]
  {P : Type w''} [AddCommGroup P] [Module k P]
  [Module C P] [Module Cᵐᵒᵖ P] [SMulCommClass C Cᵐᵒᵖ P]
  [SMulCommClass k C P] [SMulCommClass k Cᵐᵒᵖ P]
  [IsScalarTower k C P] [IsScalarTower k Cᵐᵒᵖ P]
  {S : Type s} [Semiring S]
  (ρM : S →+* Module.End k M) (ρN : S →+* Module.End k N)
  (ρP : S →+* Module.End k P)
  (hlM : ∀ (s : S) (a : A) (m : M), ρM s (a • m) = a • ρM s m)
  (hrM : ∀ (s : S) (a : A) (m : M), ρM s (MulOpposite.op a • m) = MulOpposite.op a • ρM s m)
  (hlN : ∀ (s : S) (b : B) (x : N), ρN s (b • x) = b • ρN s x)
  (hrN : ∀ (s : S) (b : B) (x : N), ρN s (MulOpposite.op b • x) = MulOpposite.op b • ρN s x)
  (hlP : ∀ (s : S) (c : C) (x : P), ρP s (c • x) = c • ρP s x)
  (hrP : ∀ (s : S) (c : C) (x : P), ρP s (MulOpposite.op c • x) = MulOpposite.op c • ρP s x)
  (g : A →ₙₐ[k] B) (h : B →ₙₐ[k] C)
  (f : M →ₗ[k] N) (f' : N →ₗ[k] P)
  (hlf : ∀ (a : A) (m : M), f (a • m) = g a • f m)
  (hrf : ∀ (a : A) (m : M), f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
  (hlf' : ∀ (b : B) (x : N), f' (b • x) = h b • f' x)
  (hrf' : ∀ (b : B) (x : N), f' (MulOpposite.op b • x) = MulOpposite.op (h b) • f' x)
  (hρ : ∀ (s : S) (m : M), f (ρM s m) = ρN s (f m))
  (hρ' : ∀ (s : S) (x : N), f' (ρN s x) = ρP s (f' x))

/-- Composition retains the original algebra order and actual coefficient composite. -/
theorem coefficientLinearHomologyMap_comp (n : ℕ) :
    letI := coefficientHomologyModule ρM hlM hrM n
    letI := coefficientHomologyModule ρN hlN hrN n
    letI := coefficientHomologyModule ρP hlP hrP n
    (coefficientLinearHomologyMap ρN ρP hlN hrN hlP hrP h f' hlf' hrf' hρ' n).comp
        (coefficientLinearHomologyMap ρM ρN hlM hrM hlN hrN g f hlf hrf hρ n) =
      coefficientLinearHomologyMap ρM ρP hlM hrM hlP hrP (h.comp g) (f'.comp f)
        (fun a m => (congrArg f' (hlf a m)).trans (hlf' (g a) (f m)))
        (fun a m => (congrArg f' (hrf a m)).trans (hrf' (g a) (f m)))
        (fun s m => (congrArg f' (hρ s m)).trans (hρ' s (f m))) n := by
  letI := coefficientHomologyModule ρM hlM hrM n
  letI := coefficientHomologyModule ρN hlN hrN n
  letI := coefficientHomologyModule ρP hlP hrP n
  apply LinearMap.ext
  intro x
  exact LinearMap.congr_fun (rawHomologyLinearMap_comp g h f f' hlf hrf hlf' hrf' n) x

end Composition

section Witnesses

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {B : Type v'} [Ring B] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {N : Type w'} [AddCommGroup N] [Module k N]
  [Module B N] [Module Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]
  [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]
  {S : Type s} [Semiring S]
  (ρM : S →+* Module.End k M) (ρN : S →+* Module.End k N)
  (hlM : ∀ (s : S) (a : A) (m : M), ρM s (a • m) = a • ρM s m)
  (hrM : ∀ (s : S) (a : A) (m : M), ρM s (MulOpposite.op a • m) = MulOpposite.op a • ρM s m)
  (hlN : ∀ (s : S) (b : B) (x : N), ρN s (b • x) = b • ρN s x)
  (hrN : ∀ (s : S) (b : B) (x : N), ρN s (MulOpposite.op b • x) = MulOpposite.op b • ρN s x)
  (g : A →ₙₐ[k] B) (f : M →ₗ[k] N)
  (hlf hlf' : ∀ (a : A) (m : M), f (a • m) = g a • f m)
  (hrf hrf' : ∀ (a : A) (m : M), f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
  (hρ hρ' : ∀ (s : S) (m : M), f (ρM s m) = ρN s (f m))

/-- Action-law witnesses do not alter the original coefficient-linear homology map. -/
theorem coefficientLinearHomologyMap_witness_independent (n : ℕ) :
    coefficientLinearHomologyMap ρM ρN hlM hrM hlN hrN g f hlf hrf hρ n =
      coefficientLinearHomologyMap ρM ρN hlM hrM hlN hrN g f hlf' hrf' hρ' n := by
  rfl

end Witnesses

end ModuleCat.Algebra.Hochschild
