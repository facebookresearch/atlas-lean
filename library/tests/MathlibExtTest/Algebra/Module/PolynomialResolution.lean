/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Module.PolynomialResolution
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Tests: finite free resolutions over polynomial rings
-/

open MathlibExt.Algebra Polynomial
open scoped LaurentPolynomial

universe u

namespace MathlibExtTest.Algebra.Module.PolynomialResolution

/-- Every finitely generated module over the polynomial ring in two variables over a field has a
finite free resolution. -/
example (k M : Type u) [Field k] [AddCommGroup M] [Module k[X][X] M] [Module.Finite k[X][X] M] :
    HasFiniteFreeResolution k[X][X] M :=
  allResolved_of_isPrincipalIdealRing.polynomial.polynomial M inferInstance

/-- Finitely generated projective modules over the Laurent polynomials in two variables over the
integers are stably free. -/
example (P : Type) [AddCommGroup P] [Module ℤ[T;T⁻¹][T;T⁻¹] P] [Module.Finite ℤ[T;T⁻¹][T;T⁻¹] P]
    [Module.Projective ℤ[T;T⁻¹][T;T⁻¹] P] : Module.IsStablyFree ℤ[T;T⁻¹][T;T⁻¹] P :=
  (allResolved_of_isPrincipalIdealRing.laurentPolynomial.laurentPolynomial P
    inferInstance).isStablyFree

/-- If every finitely generated module over a commutative ring has a finite free resolution,
so does every finitely generated module over its localization at the powers of an element. -/
example (R : Type u) [CommRing R] (h : AllResolved R) (r : R) : AllResolved (Localization.Away r) :=
  h.localization (.powers r)

/-- The integers modulo four are a principal ideal ring but not a domain, and not all their finitely
generated modules have a finite free resolution: the module with two elements has none. -/
example : IsPrincipalIdealRing (ZMod 4) ∧ ¬ IsDomain (ZMod 4) ∧ ¬ AllResolved (ZMod 4) := by
  refine ⟨IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod 4))
    ZMod.intCast_surjective, ?_, ?_⟩
  · intro h
    have h2 : (2 : ZMod 4) ≠ 0 := by decide
    exact (mul_ne_zero h2 h2) (by decide)
  have key (d : ℕ) : ∀ (M : Type) [AddCommGroup M] [Module (ZMod 4) M],
      HasFreeResolution (ZMod 4) d M → ∃ a b : ℕ, Nat.card M * 4 ^ a = 4 ^ b := by
    induction d with
    | zero =>
      intro M _ _ h
      have : Subsingleton M := h
      exact ⟨0, 0, by simp⟩
    | succ d ih =>
      intro M _ _ ⟨m, f, hf, hk⟩
      obtain ⟨a, b, h⟩ := ih _ hk
      have h1 := (LinearMap.ker f).card_eq_card_quotient_mul_card
      rw [Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv, Nat.card_fun, Nat.card_zmod,
        Nat.card_fin] at h1
      exact ⟨b, m + a, by rw [← h, ← mul_assoc, mul_comm (Nat.card M), ← h1, pow_add]⟩
  let _ : Module (ZMod 4) (ZMod 2) := Module.compHom _ (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
  intro h
  obtain ⟨d, hd⟩ := h (ZMod 2) inferInstance
  obtain ⟨a, b, h1⟩ := key d _ hd
  rw [Nat.card_zmod, show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul, ← pow_succ'] at h1
  have := Nat.pow_right_injective le_rfl h1
  omega

end MathlibExtTest.Algebra.Module.PolynomialResolution
