/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Rep.PermutationDimension
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Tests for the projective dimension of permutation representations

The examples cover a finite stabiliser, a trivial stabiliser and an infinite locally finite
stabiliser, together with the two lemmas on push-forwards for the translation of the integers.
-/

open CategoryTheory
open scoped MonoidAlgebra

namespace PermutationDimensionTests

private abbrev C := Multiplicative (ZMod 2)

private instance : Finite C := inferInstanceAs (Finite (ZMod 2))

-- The stabiliser of the point is the whole group of order two, which is invertible in `ℚ`.
example : Projective (Rep.ofMulAction ℚ C Unit) :=
  Rep.ofMulAction_projective (fun _ => inferInstance)
    fun _ => isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 Nat.card_pos.ne')

-- The translation of the integers has no nonzero fixed vector of finite support.
example (f : ℚ[ℤ]) (hf : MonoidAlgebra.mapDomainLinearMap ℚ ℚ (fun n : ℤ => n + 1) f = f) :
    f = 0 :=
  MonoidAlgebra.eq_zero_of_mapDomain_eq_self _ id (fun _ => rfl) hf

-- The multiples of the regular representation: trivial stabilisers.
example (G : Type) [Group G] : HasProjectiveDimensionLT (Rep.ofMulAction ℚ G G) 2 :=
  Rep.ofMulAction_hasProjectiveDimensionLT_two (A := fun _ => ⊥) monotone_const (1 : G)
    (by simp) (fun y => ⟨y, mul_one y⟩) (by simp) (fun _ => inferInstance) (by simp)

/- The direct sum of countably many copies of `ℤ/2`, an infinite locally finite group. -/
private abbrev E := Multiplicative (ℕ →₀ ZMod 2)

/- The elements supported below `n`. -/
private def below (n : ℕ) : Subgroup E where
  carrier := {f | ∀ i, n ≤ i → f.toAdd i = 0}
  mul_mem' {f g} hf hg i hi := by simp [hf i hi, hg i hi]
  one_mem' i _ := by simp
  inv_mem' {f} hf i hi := by simp [hf i hi]

private lemma below_finite (n : ℕ) : Finite (below n) := by
  refine Finite.of_injective (fun (f : below n) (i : Fin n) => f.1.toAdd i) fun f g h => ?_
  refine Subtype.ext (Multiplicative.toAdd.injective (Finsupp.ext fun i => ?_))
  by_cases hi : i < n
  · exact congrFun h ⟨i, hi⟩
  · rw [f.2 i (not_lt.1 hi), g.2 i (not_lt.1 hi)]

-- The trivial representation of an infinite locally finite group has projective dimension at most
-- one over `ℚ`.
example : HasProjectiveDimensionLT (Rep.ofMulAction ℚ E Unit) 2 := by
  refine Rep.ofMulAction_hasProjectiveDimensionLT_two (A := below)
    (fun m n hmn f hf i hi => hf i (hmn.trans hi)) () (fun _ _ _ => rfl)
    (fun _ => ⟨1, rfl⟩) (fun f _ => ?_) below_finite fun n => ?_
  · obtain ⟨n, hn⟩ := f.toAdd.support.bddAbove
    refine ⟨n + 1, fun i hi => ?_⟩
    by_contra h
    have := hn (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h))
    lia
  · have := below_finite n
    exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 Nat.card_pos.ne')

end PermutationDimensionTests
