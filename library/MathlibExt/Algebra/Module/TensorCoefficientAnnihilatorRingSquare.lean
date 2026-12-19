/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientSemilinearAnnihilatorCoherence

/-!
# Actual ring-square interchange for coefficient annihilator transport

Fix a commuting square of commutative rings
R --σ→ S, R --ρ→ R', S --ψ→ S', R' --σ'→ S', with ψσ=σ'ρ.
Four actual surjective semilinear coefficient maps supply the native
annihilator ideal maps along these ring homomorphisms. Every ring and
coefficient-module world is independent.

The two original transport routes give the same element of the target
coefficient annihilator ideal. The proof uses the literal ring-map
square on the original scalar, without expected ideal comparisons,
ring-map surjectivity, scalar regularity or faithful-reader hypotheses.

Common notation: \(I_R=\operatorname{Ann}_R(C)\), \(I_S=\operatorname{Ann}_S(D)\),
\(j_R:I_R\hookrightarrow R\), and \(\iota_\sigma(r)_{\rm val}=\sigma(r_{\rm val})\).

Source: actual semilinear coefficient-ideal values and the given
commuting square of original ring maps.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorCoefficientAnnihilatorRingSquare

open MathlibExt.TensorCoefficientSemilinearAnnihilatorMap

universe uR uS vR vS uC uD vC vD

variable {R : Type uR} {S : Type uS} {R' : Type vR} {S' : Type vS}
variable [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
variable {C : Type uC} {D : Type uD} {C' : Type vC} {D' : Type vD}
variable [AddCommGroup C] [Module R C] [AddCommGroup D] [Module S D]
variable [AddCommGroup C'] [Module R' C'] [AddCommGroup D'] [Module S' D']

/-- The two actual coefficient-ideal transport routes around a ring
square agree on every original scalar element. The target is the
specified native Ann_{S'}(D'), with no replacement ideal introduced.

\(\iota_\psi\iota_\sigma(r)=\iota_{\sigma\prime}\iota_\rho(r)\) for the actual commuting ring square.

Source: literal coefficient-ideal values and the original ring-map square. -/
theorem coefficientAnnihilatorRingSquare_value
    (σ : R →+* S) (ρ : R →+* R') (ψ : S →+* S') (σ' : R' →+* S')
    (hRing : ψ.comp σ = σ'.comp ρ)
    (a : C →ₛₗ[σ] D) (b : C →ₛₗ[ρ] C')
    (c : D →ₛₗ[ψ] D') (a' : C' →ₛₗ[σ'] D')
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hc : Function.Surjective c) (ha' : Function.Surjective a')
    (r : Module.annihilator R C) :
    coefficientSemilinearAnnihilatorMap ψ c hc
      (coefficientSemilinearAnnihilatorMap σ a ha r) =
    coefficientSemilinearAnnihilatorMap σ' a' ha'
      (coefficientSemilinearAnnihilatorMap ρ b hb r) := by
  apply Subtype.ext
  change ψ (σ r.val) = σ' (ρ r.val)
  exact congrArg (fun f : R →+* S' => f r.val) hRing

end MathlibExt.TensorCoefficientAnnihilatorRingSquare
