/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.DualHKRLocalComparison
public import MathlibExt.RingTheory.DiagonalBarSpecialization
import Mathlib.Algebra.Category.ModuleCat.Descent
import MathlibExt.Algebra.Category.ModuleCat.LocalizationColimits
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Dual Hochschild–Kostant–Rosenberg for smooth affine algebras

Let `A` be a smooth commutative algebra over a field `k` of characteristic zero. In every degree
`n`, the normalized cochain of a `k`-linear functional on Kähler `n`-forms is a Hochschild
cocycle. The induced map from the `k`-dual of the forms to `HHⁿ(A, A*)` is bijective.

## References

* [G. Hochschild, B. Kostant and A. Rosenberg, *Differential forms on regular affine algebras*
  (pp. 383–408)][hochschild1962differential] (not read; unverified).
* [J.-L. Loday, *Cyclic Homology* (§3.4)][Loday1998Cyclic] (not read; unverified).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild.WeakRegularLocalDiagonal
open scoped TensorProduct

namespace MathlibExt.RingTheory.DualHochschildForms

universe u
variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]
variable (p : Ideal A) [p.IsPrime]

local notation "E" => A ⊗[k] A
local notation "μ" => AlgHom.toRingHom (Algebra.TensorProduct.lmul' (S := A) k : E →ₐ[k] A)
local notation "P₀" => Ideal.comap μ p
local notation "S₀" => DiagonalStalk k A p
local notation "B₀" => Localization.AtPrime p
local notation "α₀" => algebraMap E S₀
local notation "β₀" => algebraMap A B₀
local notation "δ₀" => localDiagonalHom k A p
local notation "L" => ModuleCat.extendScalars α₀
local notation "G" => ModuleCat.extendScalars β₀
local notation "U" => ModuleCat.restrictScalars δ₀
local notation "T₀" => KoszulComplex.coefficientTensorFunctor S₀ (ModuleCat.of S₀ B₀)

attribute [local instance] DiagonalBar.diagonalAlgebra localDiagonalAlgebra
attribute [local instance] localizedBarAmbient localizedBarTower

/-- The enveloping action on the support localization is multiplication followed by localization. -/
local instance envelopingSupportAlgebra : Algebra E B₀ := ((β₀).comp μ).toAlgebra

/-- The support algebra acts by localization after multiplication. -/
local instance supportTower : @IsScalarTower E A B₀ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private theorem square_comm : (β₀).comp μ = (δ₀).comp α₀ := by
  apply RingHom.ext
  intro x
  change β₀ (μ x) = localDiagonalHom k A p (α₀ x)
  rw [localDiagonalHom, Localization.localRingHom_to_map]

/-- The two ways of passing from the global enveloping ring to the support localization agree. -/
local instance ambientTower : @IsScalarTower E S₀ B₀ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun x ↦ DFunLike.congr_fun (square_comm k A p) x

private theorem localized_target : Nonempty ((L).obj (ModuleCat.of E A) ≅ ModuleCat.of S₀ B₀) := by
  have loc : IsLocalization (Algebra.algebraMapSubmonoid A (P₀).primeCompl) B₀ := by
    change IsLocalization (Submonoid.map μ (P₀).primeCompl) B₀
    rw [diagonalPrimeCompl_map]
    infer_instance
  have push := Algebra.isPushout_of_isLocalization (P₀).primeCompl S₀ A B₀
  have push' := (Algebra.IsPushout.comm E A S₀ B₀).mp push
  let e := ModuleCat.extendScalarsLocalizationTensorEquiv (P₀).primeCompl (ModuleCat.of E A)
  exact ⟨(e.trans (Algebra.IsPushout.equiv E S₀ A B₀).toLinearEquiv).toModuleIso⟩

private theorem scalar_square_iso : Nonempty
    (((ModuleCat.extendScalars μ ⋙ G) ⋙ U) ≅ (L ⋙ T₀)) := by
  let e := eqToIso (congrArg (fun f : E →+* B₀ ↦ ModuleCat.extendScalars.{u, u, u} f)
    (square_comm k A p))
  let c := (ModuleCat.extendScalarsComp μ β₀).symm ≪≫ e ≪≫ ModuleCat.extendScalarsComp α₀ δ₀
  have ht : Nonempty ((ModuleCat.extendScalars δ₀ ⋙ U) ≅ T₀) := by
    rw [KoszulComplex.coefficientTensorFunctor_sameUniverse]
    exact ⟨Iso.refl _⟩
  obtain ⟨t⟩ := ht
  exact ⟨Functor.isoWhiskerRight c _ ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ t⟩

private theorem localized_barTor (n : ℕ) : Nonempty
    (ModuleCat.of S₀ (LocalizedModule p.primeCompl (BarHomology k A (n + 1))) ≅
      ((T₀).leftDerived (n + 1)).obj (ModuleCat.of S₀ B₀)) := by
  let flatL : PreservesFiniteLimits L := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S₀ (P₀).primeCompl))
  let flatG : PreservesFiniteLimits G := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B₀ p.primeCompl))
  let projL : (L).PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj α₀)
  have addL : (L).Additive := Functor.additive_of_preserves_binary_products _
  let P := (L).mapProjectiveResolution (DiagonalBar.resolution k A)
  let C := (DiagonalBar.complex k A).sc' (n + 2) (n + 1) n
  let H := ModuleCat.of A (BarHomology k A (n + 1))
  let e := (LocalizedModule.equivTensorProduct p.primeCompl H).trans
    (ModuleCat.extendScalarsLocalizationTensorEquiv p.primeCompl H).symm
  obtain ⟨r⟩ := nonempty_diagonalRowIso k A n
  let rowIso : (C.map (ModuleCat.extendScalars μ)).homology ≅ H :=
    ShortComplex.homologyMapIso r ≪≫ coefficientRowHomologyIso k A n
  obtain ⟨s⟩ := scalar_square_iso k A p
  obtain ⟨z⟩ := localized_target k A p
  let K := ((T₀).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  refine ⟨(U).mapIso e.toModuleIso ≪≫ (U).mapIso ((G).mapIso rowIso.symm) ≪≫
    (U).mapIso ((C.map (ModuleCat.extendScalars μ)).mapHomologyIso G).symm ≪≫
    (((C.map (ModuleCat.extendScalars μ)).map G).mapHomologyIso U).symm ≪≫
    ShortComplex.homologyMapIso (C.mapNatIso s) ≪≫ ?_ ≪≫
    (P.isoLeftDerivedObj T₀ (n + 1)).symm ≪≫ ((T₀).leftDerived (n + 1)).mapIso z⟩
  exact (K.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)).symm

end MathlibExt.RingTheory.DualHochschildForms

namespace WantedExt.AlgebraicGeometry.DualHochschildFormsWanted

open MathlibExt.RingTheory.DualHochschildForms

universe u

/-- **Dual Hochschild–Kostant–Rosenberg theorem for smooth algebras.** Let $k$ be a field of
characteristic zero, $A$ a smooth commutative $k$-algebra and $n \in \mathbb{N}$. For every
$k$-linear form $\psi$ on $\Omega^n_{A/k}$, the cochain
$(a_0, \dots, a_n) \mapsto \frac{1}{n!}\,\psi(a_0\, da_1 \wedge \dots \wedge da_n)$ is a Hochschild
cocycle ($k$-valued cochains in $n + 1$ arguments, that is, coefficients in the dual bimodule
$A^*$), and the induced map $\mathrm{Hom}_k(\Omega^n_{A/k}, k) \to HH^n(A, A^*)$ is bijective. -/
public theorem smooth_dual_hkr (k A : Type u) [Field k] [CharZero k]
    [CommRing A] [Algebra k A] [_root_.Algebra.Smooth k A] (n : ℕ) :
    ∃ h : ∀ ψ : Forms k A n →ₗ[k] k,
      hkrCochain k A n ψ ∈ TauCeti.hochschildCocycles k A k n,
      Function.Bijective (hkrOnCohomology k A n h) := by
  refine ⟨hkrCochain_mem_cocycles k A n, ?_⟩
  cases n with
  | zero => exact ⟨hkrOnCohomology_injective k A 0, hkrOnCohomology_surjective_zero k A⟩
  | succ n =>
    apply hkrOnCohomology_bijective_of_local_barTor
    intro p hp
    exact localized_barTor k A p n

end WantedExt.AlgebraicGeometry.DualHochschildFormsWanted
