/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientSemilinearAnnihilatorMap

/-!
# Actual identity, composition and scalar detection on coefficient ideals

Fix an arbitrary commutative-ring map σ:R→S and an actual surjective
σ-semilinear coefficient map a:C→D. The native coefficient-ideal map
ι_σ:Ann_R(C)→σAnn_S(D) retains each original scalar value σ(r).

Actual identity coefficients give identity; two such maps compose in
the order of the literal composite ring map. Injectivity is equivalent
to the original scalar criterion that every r∈Ann_R(C) killed by σ is
zero. This is an earned kernel criterion, with no ring-map injectivity,
regular-scalar transport or faithful-reader premise supplied.

Common notation: \(I_R=\operatorname{Ann}_R(C)\), \(I_S=\operatorname{Ann}_S(D)\),
\(j_R:I_R\hookrightarrow R\), and \(\iota_\sigma(r)_{\rm val}=\sigma(r_{\rm val})\).

Source: actual coefficient-ideal values and native semilinear identity,
composition, kernel-zero and scalar equations.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorCoefficientSemilinearAnnihilatorCoherence

open MathlibExt.TensorCoefficientSemilinearAnnihilatorMap

universe uR uS uU uC uD uE

variable {R : Type uR} {S : Type uS} {U : Type uU}
variable [CommRing R] [CommRing S] [CommRing U]
variable {C : Type uC} {D : Type uD} {E : Type uE}
variable [AddCommGroup C] [Module R C] [AddCommGroup D] [Module S D]
variable [AddCommGroup E] [Module U E]

/-- Actual identity ring and coefficient maps give the identity on
the original native coefficient annihilator ideal.

\(\iota_{\mathrm{id}}=\mathrm{id}_{I_R}\).

Source: the literal coefficient-ideal scalar value and native identity. -/
theorem coefficientSemilinearAnnihilatorMap_id :
    coefficientSemilinearAnnihilatorMap (RingHom.id R) (LinearMap.id : C →ₗ[R] C)
      (by intro c; exact ⟨c, rfl⟩) = LinearMap.id := by
  apply LinearMap.ext
  intro r
  apply Subtype.ext
  rfl

/-- Two actual surjective semilinear coefficient maps induce the
ordered ideal composition \(\iota_\tau\iota_\sigma=
\iota_{\tau\circ\sigma}\). Composite coefficient surjectivity is
earned from the two actual surjectivity witnesses.

\(\iota_\tau\iota_\sigma=\iota_{\tau\circ\sigma}\).

Source: literal ideal-map values and native semilinear/ring-map composition. -/
theorem coefficientSemilinearAnnihilatorMap_comp
    (σ : R →+* S) (τ : S →+* U)
    (a : C →ₛₗ[σ] D) (b : D →ₛₗ[τ] E)
    (ha : Function.Surjective a) (hb : Function.Surjective b) :
    (coefficientSemilinearAnnihilatorMap τ b hb).comp
      (coefficientSemilinearAnnihilatorMap σ a ha) =
    coefficientSemilinearAnnihilatorMap (τ.comp σ) (b.comp a)
      (Function.Surjective.comp hb ha) := by
  apply LinearMap.ext
  intro r
  apply Subtype.ext
  rfl

/-- The actual ideal map is injective exactly when every original
coefficient-annihilator scalar killed by σ is zero:
\(\iota_\sigma\text{ injective}\iff
\forall r\in\operatorname{Ann}_R(C),\ \sigma(r)=0\Rightarrow r=0\).
The criterion does not require injectivity of σ on all of R.

\(\iota_\sigma\text{ injective}\iff\forall r\in I_R,\ \sigma(r)=0\Rightarrow r=0\).

Source: actual semilinear kernel-zero characterization and native ideal values. -/
theorem coefficientSemilinearAnnihilatorMap_injective_iff
    (σ : R →+* S) (a : C →ₛₗ[σ] D) (ha : Function.Surjective a) :
    Function.Injective (coefficientSemilinearAnnihilatorMap σ a ha) ↔
      ∀ r : R, r ∈ Module.annihilator R C → σ r = 0 → r = 0 := by
  constructor
  · intro h r hr hσ
    have he : coefficientSemilinearAnnihilatorMap σ a ha ⟨r, hr⟩ =
        coefficientSemilinearAnnihilatorMap σ a ha 0 := by
      apply Subtype.ext
      change σ r = σ 0
      rw [map_zero]
      exact hσ
    exact congrArg Subtype.val (h he)
  · intro h
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro r hr
    apply Subtype.ext
    exact h r.val r.property (congrArg Subtype.val hr)

end MathlibExt.TensorCoefficientSemilinearAnnihilatorCoherence
