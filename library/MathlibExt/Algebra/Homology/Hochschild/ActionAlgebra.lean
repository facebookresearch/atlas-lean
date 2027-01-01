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

public import MathlibExt.Algebra.Homology.Hochschild.ActionCharacteristics
public import MathlibExt.Algebra.Homology.Linear

/-!
# Ground-compatible algebra actions on Hochschild homology

A coefficient algebra representation sends ground scalars to the original scalar
endomorphisms. The canonical complex and homology functors retain those scalars, so
the existing coefficient-ring action upgrades to an algebra representation on the
original homology carrier. Its module action has the required ground scalar tower.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w s

namespace ModuleCat.Algebra.Hochschild

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {S : Type s} [Ring S] [Algebra k S]
  (ρ : S →ₐ[k] Module.End k M)
  (hl : ∀ (s : S) (a : A) (m : M), ρ s (a • m) = a • ρ s m)
  (hr : ∀ (s : S) (a : A) (m : M), ρ s (MulOpposite.op a • m) = MulOpposite.op a • ρ s m)

/-- A ground scalar acts on the original complex by its scalar identity map. -/
theorem coefficientEndRingHom_algebraMap (c : k) :
    (coefficientEndRingHom ρ.toRingHom hl hr (algebraMap k S c)).asHom =
      c • 𝟙 (chainComplex k A M) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  change (((coefficientEndRingHom ρ.toRingHom hl hr (algebraMap k S c)).asHom).f n).hom =
    c • (LinearMap.id : Module.End k (M ⊗[k] TensorPower k n A))
  apply tensorPower_ext (k := k) (A := A) (M := M) (n := n)
  intro m a
  have hscalar : ρ.toRingHom (algebraMap k S c) m = c • m :=
    Eq.trans (LinearMap.congr_fun (ρ.commutes c) m) (Module.algebraMap_end_apply k k M c m)
  have htensor :
      (ρ.toRingHom (algebraMap k S c) m) ⊗ₜ[k] PiTensorProduct.tprod k a =
        c • (m ⊗ₜ[k] PiTensorProduct.tprod k a) :=
    Eq.trans
      (congrArg (fun m' : M => m' ⊗ₜ[k] PiTensorProduct.tprod k a) hscalar)
      (TensorProduct.smul_tmul' c m (PiTensorProduct.tprod k a)).symm
  exact Eq.trans
    (coefficientEndRingHom_f_tprod ρ.toRingHom hl hr (algebraMap k S c) n m a) htensor

/-- The original ground-scalar identity is retained on homology in every degree. -/
theorem coefficientHomologyEndRingHom_algebraMap (n : ℕ) (c : k) :
    (coefficientHomologyEndRingHom ρ.toRingHom hl hr n (algebraMap k S c)).asHom =
      c • 𝟙 (homology k A M n) := by
  let F := HomologicalComplex.homologyFunctor
    (ModuleCat.{max u v w} k) (ComplexShape.down ℕ) n
  change F.map (coefficientEndRingHom ρ.toRingHom hl hr (algebraMap k S c)).asHom = _
  have hmap_smul_id :
      F.map (c • 𝟙 (chainComplex k A M)) = c • 𝟙 (F.obj (chainComplex k A M)) :=
    Eq.trans (F.map_smul c (𝟙 (chainComplex k A M)))
      (congrArg (fun f : F.obj (chainComplex k A M) ⟶ F.obj (chainComplex k A M) => c • f)
        (F.map_id (chainComplex k A M)))
  exact Eq.trans
    (congrArg (fun f : chainComplex k A M ⟶ chainComplex k A M => F.map f)
      (coefficientEndRingHom_algebraMap ρ hl hr c)) hmap_smul_id

/-- The coefficient algebra acts by the existing homology endomorphisms. -/
def coefficientHomologyAlgHom (n : ℕ) : S →ₐ[k] Module.End k (homology k A M n).carrier :=
  { (ModuleCat.endRingEquiv (homology k A M n)).toRingHom.comp
      (coefficientHomologyEndRingHom ρ.toRingHom hl hr n) with
    commutes' := by
      intro c
      change (coefficientHomologyEndRingHom ρ.toRingHom hl hr n
        (algebraMap k S c)).asHom.hom = _
      exact (congrArg (fun f : homology k A M n ⟶ homology k A M n => f.hom)
        (coefficientHomologyEndRingHom_algebraMap ρ hl hr n c)).trans
          (Module.algebraMap_end_eq_smul_id k k (homology k A M n).carrier c).symm }

/-- The algebra representation has exactly the existing coefficient module action. -/
theorem coefficientHomologyAlgHom_apply (n : ℕ) (s : S) (x : homology k A M n) :
    coefficientHomologyAlgHom ρ hl hr n s x =
      (coefficientHomologyEndRingHom ρ.toRingHom hl hr n s).asHom.hom x := rfl

/-- The computed coefficient module agrees with the original ground action on ground scalars. -/
theorem coefficientHomologyModule_algebraMap_smul (n : ℕ) (c : k)
    (x : homology k A M n) :
    letI := coefficientHomologyModule ρ.toRingHom hl hr n
    algebraMap k S c • x = c • x := by
  letI : Module S (homology k A M n).carrier :=
    coefficientHomologyModule ρ.toRingHom hl hr n
  exact (coefficientHomologyModule_smul ρ.toRingHom hl hr n (algebraMap k S c) x).trans
    (congrArg (fun f : homology k A M n ⟶ homology k A M n => f.hom x)
      (coefficientHomologyEndRingHom_algebraMap ρ hl hr n c))

/-- The ground and coefficient actions form their actual scalar tower on homology. -/
theorem coefficientHomologyModule_isScalarTower (n : ℕ) :
    letI := coefficientHomologyModule ρ.toRingHom hl hr n
    IsScalarTower k S (homology k A M n).carrier := by
  letI := coefficientHomologyModule ρ.toRingHom hl hr n
  apply IsScalarTower.of_algebraMap_smul
  exact coefficientHomologyModule_algebraMap_smul ρ hl hr n

end ModuleCat.Algebra.Hochschild
