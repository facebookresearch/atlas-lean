/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial maps to a higher-dimensional space are not surjective

Over an infinite field `F`, no polynomial map `Fᵏ → Fⁿ` with `k < n` is surjective.

The `n` coordinate polynomials in `k` variables are algebraically dependent (the transcendence
degree of `MvPolynomial (Fin k) F` is `k`), so some nonzero polynomial `p` vanishes on them; if
the map were surjective, `p` would vanish on all of `Fⁿ`, hence be zero since `F` is infinite.

## Main results

* `MvPolynomial.not_surjective_eval_of_lt`
-/

@[expose] public section

open MvPolynomial Cardinal

namespace MvPolynomial

/-- Over an infinite field, polynomials `c : Fin n → MvPolynomial (Fin k) F` with `k < n` cannot
attain every value: the hypothesis that every `y : Fin n → F` is `(eval x (c i))ᵢ` for some `x` is
contradictory. -/
theorem not_surjective_eval_of_lt (F : Type) [Field F] [Infinite F] (k n : ℕ) (hkn : k < n)
    (c : Fin n → MvPolynomial (Fin k) F)
    (h_surj : ∀ y : Fin n → F, ∃ x : Fin k → F, ∀ i, MvPolynomial.eval x (c i) = y i) :
    False := by
  have hnotai : ¬ AlgebraicIndependent F c := by
    intro hai
    have h1 := hai.cardinalMk_le_trdeg
    simp [MvPolynomial.trdeg_of_isDomain] at h1
    omega
  rw [algebraicIndependent_iff] at hnotai
  push Not at hnotai
  obtain ⟨p, hp_eval, hp_ne⟩ := hnotai
  have hvanish : ∀ y : Fin n → F, MvPolynomial.eval y p = 0 := by
    intro y
    obtain ⟨x, hx⟩ := h_surj y
    have key := MvPolynomial.comp_aeval_apply (MvPolynomial.aeval x) (f := c) p
    rw [hp_eval, map_zero] at key
    have heq : (fun i => (MvPolynomial.aeval x) (c i)) = y := by
      ext i
      simp [MvPolynomial.aeval_eq_eval, hx i]
    rw [heq, MvPolynomial.aeval_eq_eval] at key
    exact key.symm
  exact hp_ne (MvPolynomial.funext (fun x => by simp [hvanish x]))

end MvPolynomial
