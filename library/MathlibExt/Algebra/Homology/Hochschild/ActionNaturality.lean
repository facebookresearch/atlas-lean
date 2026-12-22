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

public import MathlibExt.Algebra.Homology.Hochschild.Maps

/-!
# Naturality of commuting coefficient actions on Hochschild homology

The existing coefficient-ring representation acts on the original Hochschild complex
and its homology. An actual coefficient map that intertwines this representation and
both algebra actions induces a linear map over the coefficient ring in every degree.
The coefficient ring and both algebras can be noncommutative. Algebra and coefficient
universes remain independent through the existing raw homology map.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v v' w w' t

namespace ModuleCat.Algebra.Hochschild

section Congruence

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

/-- Equal original coefficient maps induce the same raw homology map, independently
of their action-law witnesses. -/
theorem rawHomologyLinearMap_congr_coefficients (g : A →ₙₐ[k] B)
    (f f' : M →ₗ[k] N)
    (hl : ∀ a m, f (a • m) = g a • f m)
    (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
    (hl' : ∀ a m, f' (a • m) = g a • f' m)
    (hr' : ∀ a m, f' (MulOpposite.op a • m) = MulOpposite.op (g a) • f' m)
    (hf : f = f') (n : ℕ) :
    rawHomologyLinearMap g f hl hr n = rawHomologyLinearMap g f' hl' hr' n := by
  cases hf
  rfl

end Congruence

section OriginalAction

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {S : Type t} [Semiring S]
  (ρ : S →+* Module.End k M)
  (hl : ∀ (s : S) (a : A) (m : M), ρ s (a • m) = a • ρ s m)
  (hr : ∀ (s : S) (a : A) (m : M), ρ s (MulOpposite.op a • m) = MulOpposite.op a • ρ s m)

/-- The computed module action is the homology image of the original coefficient map. -/
theorem coefficientHomologyModule_smul (n : ℕ) (s : S) (x : homology k A M n) :
    letI := coefficientHomologyModule ρ hl hr n
    s • x = (coefficientHomologyEndRingHom ρ hl hr n s).asHom.hom x := rfl

/-- The computed action agrees with the native, lift-independent raw homology map. -/
theorem coefficientHomologyModule_smul_eq_raw (n : ℕ) (s : S)
    (x : homology k A M n) :
    letI := coefficientHomologyModule ρ hl hr n
    s • x = rawHomologyLinearMap (NonUnitalAlgHom.id k A) (ρ s) (hl s) (hr s) n x := by
  letI := coefficientHomologyModule ρ hl hr n
  change (HomologicalComplex.homologyMap
    (mapInSameUniverse (NonUnitalAlgHom.id k A) (ρ s) (hl s) (hr s)) n).hom x = _
  exact LinearMap.congr_fun
    (rawHomologyLinearMap_eq_native (NonUnitalAlgHom.id k A) (ρ s) (hl s) (hr s) n).symm x

end OriginalAction

section IndependentNaturality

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
  {S : Type t} [Semiring S]
  (ρM : S →+* Module.End k M) (ρN : S →+* Module.End k N)
  (hlM : ∀ (s : S) (a : A) (m : M), ρM s (a • m) = a • ρM s m)
  (hrM : ∀ (s : S) (a : A) (m : M), ρM s (MulOpposite.op a • m) = MulOpposite.op a • ρM s m)
  (hlN : ∀ (s : S) (b : B) (x : N), ρN s (b • x) = b • ρN s x)
  (hrN : ∀ (s : S) (b : B) (x : N), ρN s (MulOpposite.op b • x) = MulOpposite.op b • ρN s x)
  (g : A →ₙₐ[k] B) (f : M →ₗ[k] N)
  (hlf : ∀ a m, f (a • m) = g a • f m)
  (hrf : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
  (hρ : ∀ s m, f (ρM s m) = ρN s (f m))

include hρ in
/-- The original scalar square remains true after the actual raw homology construction. -/
theorem rawHomologyLinearMap_action_naturality (n : ℕ) (s : S) :
    (rawHomologyLinearMap g f hlf hrf n).comp
        (rawHomologyLinearMap (NonUnitalAlgHom.id k A) (ρM s) (hlM s) (hrM s) n) =
      (rawHomologyLinearMap (NonUnitalAlgHom.id k B) (ρN s) (hlN s) (hrN s) n).comp
        (rawHomologyLinearMap g f hlf hrf n) := by
  calc
    _ = rawHomologyLinearMap g (f.comp (ρM s))
        (fun a m => (congrArg f (hlM s a m)).trans (hlf a (ρM s m)))
        (fun a m => (congrArg f (hrM s a m)).trans (hrf a (ρM s m))) n :=
      rawHomologyLinearMap_comp (NonUnitalAlgHom.id k A) g
        (ρM s) f (hlM s) (hrM s) hlf hrf n
    _ = rawHomologyLinearMap g ((ρN s).comp f)
        (fun a m => (congrArg (ρN s) (hlf a m)).trans (hlN s (g a) (f m)))
        (fun a m => (congrArg (ρN s) (hrf a m)).trans (hrN s (g a) (f m))) n := by
      apply rawHomologyLinearMap_congr_coefficients
      exact LinearMap.ext (hρ s)
    _ = _ :=
      (rawHomologyLinearMap_comp g (NonUnitalAlgHom.id k B)
        f (ρN s) hlf hrf (hlN s) (hrN s) n).symm

include hρ in
/-- Every induced map is linear over the original commuting coefficient ring. -/
theorem rawHomologyLinearMap_smul (n : ℕ) (s : S) (x : homology k A M n) :
    letI := coefficientHomologyModule ρM hlM hrM n
    letI := coefficientHomologyModule ρN hlN hrN n
    rawHomologyLinearMap g f hlf hrf n (s • x) =
      s • rawHomologyLinearMap g f hlf hrf n x := by
  letI := coefficientHomologyModule ρM hlM hrM n
  letI := coefficientHomologyModule ρN hlN hrN n
  rw [coefficientHomologyModule_smul_eq_raw, coefficientHomologyModule_smul_eq_raw]
  exact LinearMap.congr_fun
    (rawHomologyLinearMap_action_naturality ρM ρN hlM hrM hlN hrN g f hlf hrf hρ n s) x

/-- The original raw map, bundled over the commuting coefficient ring in every degree. -/
def coefficientLinearHomologyMap (n : ℕ) :
    letI := coefficientHomologyModule ρM hlM hrM n
    letI := coefficientHomologyModule ρN hlN hrN n
    homology k A M n →ₗ[S] homology k B N n := by
  letI := coefficientHomologyModule ρM hlM hrM n
  letI := coefficientHomologyModule ρN hlN hrN n
  exact
    { toFun := rawHomologyLinearMap g f hlf hrf n
      map_add' := (rawHomologyLinearMap g f hlf hrf n).map_add
      map_smul' := rawHomologyLinearMap_smul ρM ρN hlM hrM hlN hrN g f hlf hrf hρ n }

/-- The coefficient-linear map has precisely the existing raw underlying function. -/
@[simp]
theorem coefficientLinearHomologyMap_apply (n : ℕ) (x : homology k A M n) :
    coefficientLinearHomologyMap ρM ρN hlM hrM hlN hrN g f hlf hrf hρ n x =
      rawHomologyLinearMap g f hlf hrf n x := rfl

end IndependentNaturality

end ModuleCat.Algebra.Hochschild
