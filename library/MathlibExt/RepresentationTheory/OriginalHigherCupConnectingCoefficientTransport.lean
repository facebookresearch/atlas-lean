/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalIdealHigherCupCoefficientTransport
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupProductConnector

/-!
# Original connecting cups retain actual coefficient and row transport

Use the existing cup product, actual connecting map and native coefficient
naturality. An original short-complex morphism transports its connecting class
through the actual endpoint coefficient maps. The cup of that class then
transports through the original tensor coefficient map in its higher degree.
Tensor-row exactness is required only where the original cup-connector law uses it.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalHigherCupCoefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

variable {k G : Type u} [CommRing k] [Group G]

/-- **The actual original coefficient row map retains its connecting class.**
Fix original short exact rows \(S,T\) of \(G\)-representations over \(k\), an
actual original row morphism \(a:S\to T\), and \(y\in H^q(G,S_3)\). Then
\[H^{q+1}(a_1)(\delta_S y)=\delta_T(H^q(a_3)y).\]
The two endpoint maps and both connecting maps are the original native maps.

Source: derived here.
-/
theorem originalConnectingClass_coefficient_transport
    (S T : ShortComplex (Rep k G)) (hS : S.ShortExact) (hT : T.ShortExact)
    (a : S ⟶ T) (q : ℕ) (y : groupCohomology S.X₃ q) :
    groupCohomology.map (MonoidHom.id G) a.τ₁ (q + 1)
        (groupCohomology.δ hS q (q + 1) rfl y) =
      groupCohomology.δ hT q (q + 1) rfl
        (groupCohomology.map (MonoidHom.id G) a.τ₃ q y) := by
  have h := congrArg (fun f => f y) (groupCohomology.δ_naturality hS hT a q (q + 1) rfl)
  simpa only [ModuleCat.comp_apply] using h

/-- **Original higher connecting cups retain actual input and row coefficients.**
Fix original \(S,T,h_S,h_T,a\) above, representations \(A,A'\), an actual
coefficient \(f:A\to A'\), and original classes \(x\in H^p(G,A)\),
\(y\in H^q(G,S_3)\). Then
\[H^{p+q+1}(f\otimes a_1)(x\smile\delta_S y)
  =H^p(f)x\smile\delta_T(H^q(a_3)y).\]
The original degree is \(p+(q+1)\); no arbitrary tensor exactness is asserted.

Source: derived here.
-/
theorem originalHigherConnectingCup_coefficient_transport
    {A A' : Rep k G} (f : A ⟶ A')
    (S T : ShortComplex (Rep k G)) (hS : S.ShortExact) (hT : T.ShortExact)
    (a : S ⟶ T) (p q : ℕ) (x : groupCohomology A p) (y : groupCohomology S.X₃ q) :
    groupCohomology.map (MonoidHom.id G) (f ⊗ₘ a.τ₁) (p + (q + 1))
        (groupCohomology.cup G k A S.X₁ p (q + 1)
          (x ⊗ₜ[k] groupCohomology.δ hS q (q + 1) rfl y)) =
      groupCohomology.cup G k A' T.X₁ p (q + 1)
        (groupCohomology.map (MonoidHom.id G) f p x ⊗ₜ[k]
          groupCohomology.δ hT q (q + 1) rfl
            (groupCohomology.map (MonoidHom.id G) a.τ₃ q y)) := by
  rw [originalHigherCup_coefficient_transport f a.τ₁ p (q + 1) x]
  rw [originalConnectingClass_coefficient_transport S T hS hT a q y]

/-- **An original endpoint coefficient kernel kills the higher connecting cup image.**
For the same original maps, if \(H^q(a_3)y=0\), then
\[H^{p+q+1}(f\otimes a_1)(x\smile\delta_S y)=0.\]
The original connecting map sends zero to zero; the conclusion uses the actual
row and cup maps rather than an assumed connecting-class vanishing outcome.

Source: derived here.
-/
theorem originalHigherConnectingCup_zero_of_endpoint_kernel
    {A A' : Rep k G} (f : A ⟶ A')
    (S T : ShortComplex (Rep k G)) (hS : S.ShortExact) (hT : T.ShortExact)
    (a : S ⟶ T) (p q : ℕ) (x : groupCohomology A p) (y : groupCohomology S.X₃ q)
    (hy : groupCohomology.map (MonoidHom.id G) a.τ₃ q y = 0) :
    groupCohomology.map (MonoidHom.id G) (f ⊗ₘ a.τ₁) (p + (q + 1))
      (groupCohomology.cup G k A S.X₁ p (q + 1)
        (x ⊗ₜ[k] groupCohomology.δ hS q (q + 1) rfl y)) = 0 := by
  rw [originalHigherConnectingCup_coefficient_transport f S T hS hT a p q x y, hy,
    map_zero, TensorProduct.tmul_zero]
  exact map_zero _

end MathlibExt.OriginalHigherCupCoefficients
