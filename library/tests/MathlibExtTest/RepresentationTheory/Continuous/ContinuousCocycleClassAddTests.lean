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

import MathlibExt.RepresentationTheory.Continuous.ContinuousCocycleClassAdd

noncomputable section

open CategoryTheory TopRep ContRepresentation

universe u v

variable {k : Type u} {G : Type v} [Ring k] [Group G] [TopologicalSpace k]
  [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousAdd k] [ContinuousSMul k k]
variable (X : TopRep k G) (c₁ c₂ : G → X)
variable (hc₁ : ∀ g h, c₁ (g * h) = X.ρ g (c₁ h) + c₁ g)
variable (hc₂ : ∀ g h, c₂ (g * h) = X.ρ g (c₂ h) + c₂ g)
variable (hc₁₂ : ∀ g h, (c₁ + c₂) (g * h) =
  X.ρ g ((c₁ + c₂) h) + (c₁ + c₂) g)
variable (hcont₁ : Continuous (fun p : G × G => X.ρ p.1 (c₁ (p.1⁻¹ * p.2))))
variable (hcont₂ : Continuous (fun p : G × G => X.ρ p.1 (c₂ (p.1⁻¹ * p.2))))
variable (hcont₁₂ : Continuous (fun p : G × G =>
  X.ρ p.1 ((c₁ + c₂) (p.1⁻¹ * p.2))))

example :
    ContinuousCohomology.oneCohomClassMor X (c₁ + c₂) hc₁₂ hcont₁₂ =
      ContinuousCohomology.oneCohomClassMor X c₁ hc₁ hcont₁ +
        ContinuousCohomology.oneCohomClassMor X c₂ hc₂ hcont₂ :=
  ContinuousCohomology.oneCohomClassMor_add X c₁ c₂
    hc₁ hc₂ hc₁₂ hcont₁ hcont₂ hcont₁₂

example : ContinuousCohomology.oneCohomClassMor X 0 (by simp)
    (by simpa using (continuous_const : Continuous (fun _ : G × G => (0 : X)))) = 0 :=
  ContinuousCohomology.oneCohomClassMor_zero X (by simp)
    (by simpa using (continuous_const : Continuous (fun _ : G × G => (0 : X))))
