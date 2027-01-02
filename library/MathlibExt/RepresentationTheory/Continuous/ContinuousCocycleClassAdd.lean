/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua
-/
module

public import MathlibExt.RepresentationTheory.Continuous.ContinuousCocycleClass

/-!
# Additivity of continuous degree-one class constructors

The homogeneous cochain and continuous-cohomology class associated to a sum
of inhomogeneous additive cocycles are the sums of the corresponding
constructions.  Cocycle and continuity proofs are kept explicit; proof
irrelevance removes any dependence on their particular terms.

Nonclaims: no multiplicative coefficient structure, Kummer construction,
comparison theorem, or vanishing result is asserted.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

universe u v

variable {k : Type u} {G : Type v} [Ring k] [Group G] [TopologicalSpace k]
  [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousAdd k] [ContinuousSMul k k]

namespace ContinuousCohomology

omit [ContinuousAdd k] [ContinuousSMul k k] in
/-- The homogeneous cochain constructor preserves pointwise addition. -/
theorem homOneCochain_add (X : TopRep k G) (c₁ c₂ : G → X)
    (hcont₁ : Continuous (fun p : G × G => X.ρ p.1 (c₁ (p.1⁻¹ * p.2))))
    (hcont₂ : Continuous (fun p : G × G => X.ρ p.1 (c₂ (p.1⁻¹ * p.2))))
    (hcont₁₂ : Continuous (fun p : G × G =>
      X.ρ p.1 ((c₁ + c₂) (p.1⁻¹ * p.2)))) :
    homOneCochain X (c₁ + c₂) hcont₁₂ =
      homOneCochain X c₁ hcont₁ + homOneCochain X c₂ hcont₂ := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  apply ContinuousMap.ext
  intro h
  change X.ρ g (c₁ (g⁻¹ * h) + c₂ (g⁻¹ * h)) =
    X.ρ g (c₁ (g⁻¹ * h)) + X.ρ g (c₂ (g⁻¹ * h))
  exact map_add _ _ _

omit [ContinuousAdd k] [ContinuousSMul k k] in
/-- The homogeneous cochain associated to the zero cocycle is zero. -/
theorem homOneCochain_zero (X : TopRep k G)
    (hcont : Continuous (fun p : G × G => X.ρ p.1 ((0 : G → X) (p.1⁻¹ * p.2)))) :
    homOneCochain X 0 hcont = 0 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  apply ContinuousMap.ext
  intro h
  change X.ρ g 0 = 0
  exact map_zero _

/-- The packaged continuous degree-one cycle morphism preserves pointwise
addition of cocycles. -/
theorem oneCocycleMor_add (X : TopRep k G) (c₁ c₂ : G → X)
    (hc₁ : ∀ g h, c₁ (g * h) = X.ρ g (c₁ h) + c₁ g)
    (hc₂ : ∀ g h, c₂ (g * h) = X.ρ g (c₂ h) + c₂ g)
    (hc₁₂ : ∀ g h, (c₁ + c₂) (g * h) =
      X.ρ g ((c₁ + c₂) h) + (c₁ + c₂) g)
    (hcont₁ : Continuous (fun p : G × G => X.ρ p.1 (c₁ (p.1⁻¹ * p.2))))
    (hcont₂ : Continuous (fun p : G × G => X.ρ p.1 (c₂ (p.1⁻¹ * p.2))))
    (hcont₁₂ : Continuous (fun p : G × G =>
      X.ρ p.1 ((c₁ + c₂) (p.1⁻¹ * p.2)))) :
    oneCocycleMor X (c₁ + c₂) hc₁₂ hcont₁₂ =
      oneCocycleMor X c₁ hc₁ hcont₁ +
        oneCocycleMor X c₂ hc₂ hcont₂ := by
  apply (cancel_mono ((homogeneousCochains X).iCycles 1)).1
  simp only [oneCocycleMor]
  rw [HomologicalComplex.liftCycles_i, Preadditive.add_comp,
    HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
  ext r g h
  change r.down • (homOneCochain X (c₁ + c₂) hcont₁₂).val g h =
    r.down • (homOneCochain X c₁ hcont₁).val g h +
      r.down • (homOneCochain X c₂ hcont₂).val g h
  rw [homOneCochain_add X c₁ c₂ hcont₁ hcont₂ hcont₁₂]
  exact smul_add _ _ _

/-- The packaged continuous cycle morphism associated to the zero cocycle is
the zero morphism. -/
theorem oneCocycleMor_zero (X : TopRep k G)
    (hc : ∀ g h, (0 : G → X) (g * h) = X.ρ g ((0 : G → X) h) + (0 : G → X) g)
    (hcont : Continuous (fun p : G × G => X.ρ p.1 ((0 : G → X) (p.1⁻¹ * p.2)))) :
    oneCocycleMor X 0 hc hcont = 0 := by
  apply (cancel_mono ((homogeneousCochains X).iCycles 1)).1
  simp only [oneCocycleMor, HomologicalComplex.liftCycles_i,
    CategoryTheory.Limits.zero_comp]
  ext r g h
  change r.down • (homOneCochain X 0 hcont).val g h = 0
  rw [homOneCochain_zero X hcont]
  simp

/-- The continuous degree-one cohomology-class morphism preserves pointwise
addition of cocycles. -/
theorem oneCohomClassMor_add (X : TopRep k G) (c₁ c₂ : G → X)
    (hc₁ : ∀ g h, c₁ (g * h) = X.ρ g (c₁ h) + c₁ g)
    (hc₂ : ∀ g h, c₂ (g * h) = X.ρ g (c₂ h) + c₂ g)
    (hc₁₂ : ∀ g h, (c₁ + c₂) (g * h) =
      X.ρ g ((c₁ + c₂) h) + (c₁ + c₂) g)
    (hcont₁ : Continuous (fun p : G × G => X.ρ p.1 (c₁ (p.1⁻¹ * p.2))))
    (hcont₂ : Continuous (fun p : G × G => X.ρ p.1 (c₂ (p.1⁻¹ * p.2))))
    (hcont₁₂ : Continuous (fun p : G × G =>
      X.ρ p.1 ((c₁ + c₂) (p.1⁻¹ * p.2)))) :
    oneCohomClassMor X (c₁ + c₂) hc₁₂ hcont₁₂ =
      oneCohomClassMor X c₁ hc₁ hcont₁ +
        oneCohomClassMor X c₂ hc₂ hcont₂ := by
  unfold oneCohomClassMor
  rw [oneCocycleMor_add X c₁ c₂ hc₁ hc₂ hc₁₂
    hcont₁ hcont₂ hcont₁₂, Preadditive.add_comp]

/-- The continuous cohomology-class morphism associated to the zero cocycle is
the zero morphism. -/
theorem oneCohomClassMor_zero (X : TopRep k G)
    (hc : ∀ g h, (0 : G → X) (g * h) = X.ρ g ((0 : G → X) h) + (0 : G → X) g)
    (hcont : Continuous (fun p : G × G => X.ρ p.1 ((0 : G → X) (p.1⁻¹ * p.2)))) :
    oneCohomClassMor X 0 hc hcont = 0 := by
  unfold oneCohomClassMor
  rw [oneCocycleMor_zero X hc hcont, CategoryTheory.Limits.zero_comp]

end ContinuousCohomology
