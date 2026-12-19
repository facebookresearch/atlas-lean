/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalHigherCupCoefficientZeroTransport

/-!
# Original higher cup coefficient routes retain native composition

The existing cup naturality law and native group-cohomology map composition
retain two successive original coefficient routes. The original cup lives in
the tensor coefficient representation, and the actual composed tensor map is
used at its sum degree. No tensor preservation or new cup factory is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalHigherCupCoefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

variable {k G : Type u} [CommRing k] [Group G]

/-- **Two original coefficient routes retain the actual transported higher cup.**
Fix \(A_0,A_1,A_2,B_0,B_1,B_2\), actual coefficient maps
\(f_i:A_i\to A_{i+1}\), \(g_i:B_i\to B_{i+1}\), and original classes
\(x\in H^p(G,A_0)\), \(y\in H^q(G,B_0)\). The composed native route satisfies
\[H^{p+q}((f_0f_1)\otimes(g_0g_1))(x\smile y)
  =H^p(f_0f_1)(x)\smile H^q(g_0g_1)(y).\]
All maps are original coefficient compositions, not chosen comparison isomorphisms.

Source: derived here.
-/
theorem originalHigherCup_two_route_transport
    {A₀ A₁ A₂ B₀ B₁ B₂ : Rep k G}
    (f₀ : A₀ ⟶ A₁) (f₁ : A₁ ⟶ A₂) (g₀ : B₀ ⟶ B₁) (g₁ : B₁ ⟶ B₂)
    (p q : ℕ) (x : groupCohomology A₀ p) (y : groupCohomology B₀ q) :
    groupCohomology.map (MonoidHom.id G) ((f₀ ≫ f₁) ⊗ₘ (g₀ ≫ g₁)) (p + q)
        (groupCohomology.cup G k A₀ B₀ p q (x ⊗ₜ[k] y)) =
      groupCohomology.cup G k A₂ B₂ p q
        (groupCohomology.map (MonoidHom.id G) (f₀ ≫ f₁) p x ⊗ₜ[k]
          groupCohomology.map (MonoidHom.id G) (g₀ ≫ g₁) q y) :=
  originalHigherCup_coefficient_transport (f₀ ≫ f₁) (g₀ ≫ g₁) p q x y

/-- **The actual tensor-coefficient cup route is the native composition of the two routes.**
For the same original \(f_0,f_1,g_0,g_1,p,q\), the actual sum-degree maps satisfy
\[H^{p+q}(f_0\otimes g_0)H^{p+q}(f_1\otimes g_1)
  =H^{p+q}((f_0f_1)\otimes(g_0g_1)).\]
This uses the original tensor morphism composition and native cohomology map law.

Source: derived here.
-/
theorem originalHigherCup_tensor_route_composition
    {A₀ A₁ A₂ B₀ B₁ B₂ : Rep k G}
    (f₀ : A₀ ⟶ A₁) (f₁ : A₁ ⟶ A₂) (g₀ : B₀ ⟶ B₁) (g₁ : B₁ ⟶ B₂)
    (p q : ℕ) :
    groupCohomology.map (MonoidHom.id G) (f₀ ⊗ₘ g₀) (p + q) ≫
        groupCohomology.map (MonoidHom.id G) (f₁ ⊗ₘ g₁) (p + q) =
      groupCohomology.map (MonoidHom.id G) ((f₀ ≫ f₁) ⊗ₘ (g₀ ≫ g₁)) (p + q) := by
  rw [← groupCohomology.map_id_comp]
  rw [tensorHom_comp_tensorHom]

/-- **An original first-stage coefficient kernel kills the whole higher cup route.**
For the original data above, if \(H^p(f_0)(x)=0\), then the actual composed
output coefficient kills the original cup:
\[H^{p+q}((f_0f_1)\otimes(g_0g_1))(x\smile y)=0.\]
The second original route is arbitrary; no source or tensor flatness is assumed.

Source: derived here.
-/
theorem originalHigherCup_two_route_zero_of_first_left_kernel
    {A₀ A₁ A₂ B₀ B₁ B₂ : Rep k G}
    (f₀ : A₀ ⟶ A₁) (f₁ : A₁ ⟶ A₂) (g₀ : B₀ ⟶ B₁) (g₁ : B₁ ⟶ B₂)
    (p q : ℕ) (x : groupCohomology A₀ p) (y : groupCohomology B₀ q)
    (hx : groupCohomology.map (MonoidHom.id G) f₀ p x = 0) :
    groupCohomology.map (MonoidHom.id G) ((f₀ ≫ f₁) ⊗ₘ (g₀ ≫ g₁)) (p + q)
      (groupCohomology.cup G k A₀ B₀ p q (x ⊗ₜ[k] y)) = 0 := by
  apply originalHigherCup_zero_of_left_coefficient_kernel (f₀ ≫ f₁) (g₀ ≫ g₁) p q x y
  rw [groupCohomology.map_id_comp]
  change groupCohomology.map (MonoidHom.id G) f₁ p
    (groupCohomology.map (MonoidHom.id G) f₀ p x) = 0
  rw [hx, map_zero]

end MathlibExt.OriginalHigherCupCoefficients
