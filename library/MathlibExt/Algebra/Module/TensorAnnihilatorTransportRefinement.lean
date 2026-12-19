/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientSemilinearAnnihilatorCoherence
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Ordered refinement of actual annihilator tensor transports

Fix σ:R→S and τ:S→U between commutative rings. Actual surjective
semilinear coefficient maps C→D→E earn the corresponding native
coefficient-ideal maps. Raw semilinear module maps A→B→C' may be any
specified original connecting-cokernel comparisons. All worlds are
independent.

Their tensor transports preserve ordered composition over τ∘σ. This
uses the actual coefficient-ideal refinement law and native tensor-map
composition, rather than supplied comparison isomorphisms or faithful
readers. Neither ring map is required to be surjective.

Common notation: \(I_R=\operatorname{Ann}_R(C)\), \(I_S=\operatorname{Ann}_S(D)\),
and \(I_U=\operatorname{Ann}_U(E)\); raw maps are \(\phi:A\to_\sigma B\), \(\psi:B\to_\tau F\).

Source: actual coefficient-ideal composition and native semilinear
TensorProduct.map composition.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorAnnihilatorTransportRefinement

open MathlibExt.TensorCoefficientSemilinearAnnihilatorMap
open MathlibExt.TensorCoefficientSemilinearAnnihilatorCoherence

universe uR uS uU uC uD uE uA uB uF

variable {R : Type uR} {S : Type uS} {U : Type uU}
variable [CommRing R] [CommRing S] [CommRing U]
variable {C : Type uC} {D : Type uD} {E : Type uE}
variable [AddCommGroup C] [Module R C] [AddCommGroup D] [Module S D]
variable [AddCommGroup E] [Module U E]
variable {A : Type uA} {B : Type uB} {F : Type uF}
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module S B]
variable [AddCommGroup F] [Module U F]

/-- Actual annihilator tensor transports preserve ordered refinement:
\((\iota_\tau\otimes\psi)(\iota_\sigma\otimes\phi)
=\iota_{\tau\circ\sigma}\otimes(\psi\phi)\).
All coefficient and module worlds remain independent, and composite
coefficient surjectivity is earned from the two actual witnesses.

\((\iota_\tau\otimes\psi)(\iota_\sigma\otimes\phi)=\iota_{\tau\circ\sigma}\otimes(\psi\phi)\).

Source: native semilinear tensor composition and actual ideal-map composition. -/
theorem annihilatorTensorTransport_comp
    (σ : R →+* S) (τ : S →+* U)
    (a : C →ₛₗ[σ] D) (b : D →ₛₗ[τ] E)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (φ : A →ₛₗ[σ] B) (ψ : B →ₛₗ[τ] F) :
    (TensorProduct.map (coefficientSemilinearAnnihilatorMap τ b hb) ψ).comp
      (TensorProduct.map (coefficientSemilinearAnnihilatorMap σ a ha) φ) =
    TensorProduct.map
      (coefficientSemilinearAnnihilatorMap (τ.comp σ) (b.comp a)
        (Function.Surjective.comp hb ha)) (ψ.comp φ) := by
  rw [← TensorProduct.map_comp, coefficientSemilinearAnnihilatorMap_comp]

end MathlibExt.TensorAnnihilatorTransportRefinement
