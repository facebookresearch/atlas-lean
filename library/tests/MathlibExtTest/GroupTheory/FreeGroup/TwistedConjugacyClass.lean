/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.TwistedConjugacyClass

/-!
# Tests for polynomial maps on twisted conjugacy classes

For the identity permutation the twisted conjugacy classes are the conjugacy classes, so polynomial
class functions separate the conjugacy classes of a free group of any rank. For the exchange of two
generators, a generator and its square lie in different classes.
-/

namespace MathlibExtTest.GroupTheory.FreeGroup.TwistedConjugacyClass

example {I : Type} {x y : FreeGroup I} (h : ¬ IsConj x y) :
    ∃ (d : ℕ) (f : FreeGroup I → ℤ), Group.IsPolynomialMap d f ∧
      (∀ a b, IsConj a b → f a = f b) ∧ f x ≠ f y := by
  obtain ⟨d, f, hf, hc, hlt, -⟩ := FreeGroup.exists_isPolynomialMap_twisted (1 : Equiv.Perm I)
    (x := x) (y := y) fun w hw => h (isConj_iff.mpr ⟨w, by simpa using hw⟩)
  refine ⟨d, f, hf, fun a b hab => ?_, hlt.ne'⟩
  obtain ⟨w, rfl⟩ := isConj_iff.mp hab
  simpa using (hc w a).symm

-- Twisted conjugation by a permutation of the basis preserves the exponent sum.
example : ∃ (d : ℕ) (f : FreeGroup (Fin 2) → ℤ), Group.IsPolynomialMap d f ∧
    (∀ w z, f (w * z * (FreeGroup.map (Equiv.swap (0 : Fin 2) 1) w)⁻¹) = f z) ∧
      f (FreeGroup.of 0 ^ 2) ≠ f (FreeGroup.of 0) := by
  let s : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  have hs (w : FreeGroup (Fin 2)) : s (FreeGroup.map (Equiv.swap (0 : Fin 2) 1) w) = s w := by
    have : s.comp (FreeGroup.map (Equiv.swap (0 : Fin 2) 1)) = s :=
      FreeGroup.ext_hom _ _ fun i => by simp [s]
    exact DFunLike.congr_fun this w
  obtain ⟨d, f, hf, hc, hlt, -⟩ :=
    FreeGroup.exists_isPolynomialMap_twisted (Equiv.swap (0 : Fin 2) 1)
    (x := FreeGroup.of 0 ^ 2) (y := FreeGroup.of 0) fun w hw => by
      have := congrArg s hw
      rw [map_mul, map_mul, map_inv, hs, mul_inv_cancel_comm] at this
      simp [s, ← ofAdd_nsmul] at this
  exact ⟨d, f, hf, hc, hlt.ne'⟩

end MathlibExtTest.GroupTheory.FreeGroup.TwistedConjugacyClass
