/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DirectSummandPerfectoidDefs
import MathlibExt.AlgebraicGeometry.DirectSummandTower

/-!
# Tests for the direct summand theorem's algebraic constructions

Compare the two formulations of annihilation by powers of a principal ideal, compose root
adjunctions, and check reduction in a perfectoid ring.
-/

open DirectSummandAux.Internal

universe u

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]

example (x : A) (h : FlatModPow A x M) : FlatModIdeal A (Ideal.span {x}) M := by
  intro n U V _ _ _ _ i hi hV
  exact h n U V i hi (hV _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) n))

example (x : A) (h : FaithfulModIdeal A (Ideal.span {x}) M) : FaithfulModPow A x M := by
  intro n V _ _ hV
  apply h n V
  intro r hr y
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hr
  obtain ⟨c, rfl⟩ := hr
  rw [mul_smul, hV, smul_zero]

open DirectSummandAux.Internal.RootTower

example (p : ℕ) (x : A) (y : Stage p x 0) :
    transition p x 1 2 (by decide) (transition p x 0 1 (by decide) y) =
      transition p x 0 2 (by decide) y :=
  DirectedSystem.map_map' (transition p x) (Nat.le_succ 0) (Nat.le_succ 1) y

example (p : ℕ) (x : A) : Roots p (algebraMap A (Carrier p x) x) (root p x) := by
  refine ⟨?_, root_succ p x⟩
  simpa only [pow_zero, pow_one, AlgHom.commutes] using congrArg (incl p x 0) (root_pow p x 0)

example (p : ℕ) (x : A) : (red p 0 x : modP A p 0) = 0 := by
  rw [red, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_zero]
  exact one_dvd _

example (p : ℕ) (a : ℕ → A) (h : Perfectoid p a) (x : A) :
    (red p 1 x : modP A p 1) ^ p = 0 ↔ a 1 ∣ x := by
  rw [← map_pow, red, Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton]
  refine ⟨h.ker x, ?_⟩
  rintro ⟨y, rfl⟩
  rw [mul_pow, show a 1 ^ p = (p : A) from (h.roots.succ 0).trans h.roots.zero]
  exact dvd_mul_right _ _
