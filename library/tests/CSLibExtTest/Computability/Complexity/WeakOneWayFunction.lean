/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.WeakOneWayFunction
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-! # Tests for weak one-way functions -/

namespace CSLibExtTest.Computability.Complexity.WeakOneWayFunction

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding

-- A polynomial-time function that every polynomial-time inverter inverts with negligible
-- probability is weakly one-way.
example (f : List Bool → List Bool) (hf : IsPolyTime f)
    (hneg : ∀ (q : Polynomial ℕ) (inv : ℕ × List Bool × List Bool → List Bool),
      IsPolyTime inv → Negligible (fun n => funInvertSucc f inv n (q.eval n))) :
    IsWeakOneWayFunction f :=
  isWeakOneWayFunction_of_negligible hf hneg

-- The inverter that returns the output it receives inverts the identity at every length,
-- whatever the number of coins.
private theorem funInvertSucc_id (n m : ℕ) : funInvertSucc id (fun t => t.2.1) n m = 1 := by
  simp [funInvertSucc_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_bool, pow_add]

example (n m : ℕ) : funInvertSucc id (fun t => t.2.1) n m = 1 :=
  funInvertSucc_id n m

-- So the identity is not weakly one-way: weak hardness asks every inverter to fail with
-- probability at least `1 / p n` from some length on.
example : ¬ IsWeakOneWayFunction id := by
  rw [isWeakOneWayFunction_iff]
  rintro ⟨-, p, hp⟩
  have hraw : PolyRaw (fun t : ℕ × List Bool × List Bool => t.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  obtain ⟨N, hN⟩ := hp 0 _ hraw.isPolyTime
  obtain ⟨h1, h2⟩ := hN N le_rfl
  rw [funInvertSucc_id] at h2
  have hpos : (0 : ℚ) < 1 / ((p.eval N : ℕ) : ℚ) := by
    have : (1 : ℚ) ≤ ((p.eval N : ℕ) : ℚ) := by exact_mod_cast h1
    positivity
  linarith

end CSLibExtTest.Computability.Complexity.WeakOneWayFunction
