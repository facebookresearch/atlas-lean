/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SplittingAutomorphismSolubleNilpotentKourovka1Problem10

/-!
# Tests for soluble groups with a splitting automorphism

The hypotheses of the fixed-point-free theorem hold together on an infinite group. Inner
automorphisms of a group of exponent `n` are splitting with respect to `n` and have fixed points.
-/

open MathlibExt.GroupTheory.SplittingAutomorphismSolubleNilpotentKourovka1Problem10Wanted

private def inversion : MulAut (Multiplicative ℤ) := MulEquiv.inv _

private theorem isSplitting_inversion : IsSplitting inversion 2 := fun g =>
  show g * (g⁻¹ * 1) = 1 by simp

private theorem eq_one_of_inversion_eq (g : Multiplicative ℤ) (hg : inversion g = g) : g = 1 := by
  have h : -g.toAdd = g.toAdd := congrArg Multiplicative.toAdd hg
  exact Multiplicative.toAdd.injective (show g.toAdd = 0 by lia)

private theorem orderOf_inversion : orderOf inversion = 2 := by
  refine orderOf_eq_prime (MulEquiv.ext fun g => inv_inv g) fun h => ?_
  have h1 := eq_one_of_inversion_eq (Multiplicative.ofAdd 1) (DFunLike.congr_fun h _)
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

-- All hypotheses of the fixed-point-free theorem hold for inversion of the infinite cyclic group.
example : Group.IsNilpotent (Multiplicative ℤ) :=
  regularSplittingAutSolubleNilpotent_holds _ 2 inversion Nat.prime_two orderOf_inversion
    isSplitting_inversion eq_one_of_inversion_eq inferInstance

-- The identity of a nontrivial torsion-free group is not splitting.
example : ¬ IsSplitting (1 : MulAut (Multiplicative ℤ)) 2 := fun h =>
  absurd (congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd 1))) (by decide)

-- Conjugation by `h` is splitting on a group of exponent dividing `n`, and it fixes `h`.
example {G : Type} [Group G] {n : ℕ} (hG : ∀ g : G, g ^ n = 1) (h : G) :
    IsSplitting (MulAut.conj h) n ∧ MulAut.conj h h = h := by
  have key (g : G) (k : ℕ) : ((List.range k).map fun i => (MulAut.conj h ^ i) g).prod =
      (g * h) ^ k * (h ^ k)⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.prod_range_succ, ih, ← map_pow, MulAut.conj_apply, pow_succ (g * h), pow_succ' h]
      group
  refine ⟨fun g => ?_, by simp⟩
  rw [key, hG, hG, inv_one, one_mul]
