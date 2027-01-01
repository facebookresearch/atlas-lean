/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AbelianVarietyTateDuality

/-! Tests for `MathlibExt.AlgebraicGeometry.AbelianVarietyTateDuality`. -/

open CategoryTheory CategoryTheory.MonObj CategoryTheory.MonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AbelianSchemes
open MathlibExt.AlgebraicGeometry.ContinuousAdicCoefficients
open MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators
open MathlibExt.AlgebraicGeometry.ProEtaleCohomologyFunctoriality
open WantedExt.AlgebraicGeometry.AbelianVarietyTateDualityWanted

namespace AbelianVarietyTateDualityTest

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]

/-- The first `ℓ`-adic cohomology of the geometric fibre of an abelian variety. -/
noncomputable abbrev HOne (A : AbelianScheme (Spec (.of k))) :=
  Cohomology ℤ_[ℓ] (geometricFibre A.model K)
    (continuousModuleSheaf ℤ_[ℓ] (ULift.{1} ℤ_[ℓ]) (geometricFibre A.model K)) 1

/-- The Tate module of the group of `K`-points of an abelian variety. -/
noncomputable abbrev Tate (A : AbelianScheme (Spec (.of k))) :=
  TateModule ℓ (Additive (A.Points (Over.mk (fieldMap k K))))

/-- `Spec σ`, as a morphism over `Spec k`. -/
noncomputable def specAut (σ : K ≃ₐ[k] K) : Over.mk (fieldMap k K) ⟶ Over.mk (fieldMap k K) :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) σ.toAlgHom.comp_algebraMap)

/-- The action of `σ` on the `K`-points of `A`. -/
noncomputable def pointsAction (A : AbelianScheme (Spec (.of k))) (σ : K ≃ₐ[k] K) :
    Additive (A.Points (Over.mk (fieldMap k K))) →+
      Additive (A.Points (Over.mk (fieldMap k K))) :=
  (MonoidHom.mk' (fun P : A.Points (Over.mk (fieldMap k K)) ↦ specAut K σ ≫ P)
    fun P Q ↦ comp_mul (specAut K σ) P Q).toAdditive

/-- The compatibility with `Gal(K/k)` applies to the action on points, for every `σ`. -/
example [IsSepClosure k K] (A : AbelianScheme (Spec (.of k))) (hℓ : ℓ ≠ ringChar k) :
    ∃ φ : HOne ℓ K A ≃ₗ[ℤ_[ℓ]] Module.Dual ℤ_[ℓ] (Tate ℓ K A), ∀ (σ : K ≃ₐ[k] K) x t,
      φ (continuousCohomologyPullback ℤ_[ℓ] (ULift.{1} ℤ_[ℓ]) (galoisSchemeOperator A.model K σ)
          1 x)
        (MathlibExt.Algebra.Module.Torsion.TateModule.map (pointsAction K A σ) t) = φ x t := by
  obtain ⟨φ, hφ⟩ := h1_linearEquiv_dual_tateModule ℓ k K A hℓ
  exact ⟨φ, fun σ ↦ hφ σ (pointsAction K A σ) fun _ ↦ rfl⟩

/-- The case of the rational numbers and `ℓ = 2`. -/
example (A : AbelianScheme (Spec (.of ℚ))) : Nonempty (HOne 2 (AlgebraicClosure ℚ) A ≃ₗ[ℤ_[2]]
    Module.Dual ℤ_[2] (Tate 2 (AlgebraicClosure ℚ) A)) :=
  ⟨(h1_linearEquiv_dual_tateModule 2 ℚ (AlgebraicClosure ℚ) A
    (by rw [ringChar.eq_zero]; decide)).choose⟩

/-- The case of a separably closed base field. -/
example [IsSepClosed K] (A : AbelianScheme (Spec (.of K))) (hℓ : ℓ ≠ ringChar K) :
    Nonempty (HOne ℓ K A ≃ₗ[ℤ_[ℓ]] Module.Dual ℤ_[ℓ] (Tate ℓ K A)) :=
  ⟨(h1_linearEquiv_dual_tateModule ℓ K K A hℓ).choose⟩

/-- The trivial abelian variety. -/
noncomputable def trivial : AbelianScheme (Spec (.of k)) where
  model := 𝟙_ (Over (Spec (.of k)))
  smooth := inferInstanceAs (Smooth (𝟙 _))
  proper := inferInstanceAs (IsProper (𝟙 _))
  connected := by
    change GeometricallyConnected (𝟙 _)
    constructor
    intro K _ y Z fst snd h
    have : IsIso snd := h.isIso_snd_of_isIso
    exact snd.homeomorph.connectedSpace_iff.mpr inferInstance

/-- The trivial abelian variety has no cohomology in degree one. -/
example [IsSepClosure k K] (hℓ : ℓ ≠ ringChar k) (x : HOne ℓ K (trivial (k := k))) : x = 0 := by
  obtain ⟨φ, -⟩ := h1_linearEquiv_dual_tateModule ℓ k K trivial hℓ
  have h (t : Tate ℓ K (trivial (k := k))) : t = 0 :=
    Subtype.ext (funext fun _ ↦
      Additive.toMul.injective (CartesianMonoidalCategory.toUnit_unique _ _))
  refine φ.injective (LinearMap.ext fun t ↦ ?_)
  rw [h t, map_zero, map_zero]

end AbelianVarietyTateDualityTest
