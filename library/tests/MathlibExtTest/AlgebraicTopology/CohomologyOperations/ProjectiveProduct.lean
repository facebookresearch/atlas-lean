/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CohomologyOperations.ProjectiveProduct.IntegralDifferential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.CharP.Frobenius

noncomputable section

open ProjectiveProduct MvPolynomial

-- In the first square the two paths to the even-even corner cancel, not add to a new class.
example : beta (x * y) = mixed ∧ beta mixed = 0 := by
  refine ⟨?_, beta_mixed⟩; rw [beta_mul, beta_X, beta_X]; unfold mixed; ring

-- The mixed class is nonzero; and the unit, unlike the mixed class, is not a boundary.
example : mixed ≠ 0 ∧ (∃ g, beta g = mixed) ∧ ¬ ∃ g, beta g = 1 := by
  have h : mixed ≠ 0 := by
    intro e
    have he : (0 : P) ^ 2 + mixed * (1 : P) ^ 2 = 0 := by simp [e]
    exact one_ne_zero ((normal_zero _ _).mp he).2
  refine ⟨h, (boundary_iff _).mpr ⟨beta_mixed, by simp [mixed, x, y]⟩, ?_⟩
  intro hb; exact one_ne_zero (by simpa using ((boundary_iff _).mp hb).2 : (1 : K) = 0)

-- Odd and even exponents can be chosen independently, not just at degree one.
example : beta (x ^ 5 * y ^ 4) = x ^ 6 * y ^ 4 := by
  rw [beta_bidegree]
  have h₅ : ((5 : ℕ) : P) = 1 := (CharTwo.natCast_eq_mod 5).trans (by norm_num)
  have h₄ : ((4 : ℕ) : P) = 0 := (CharTwo.natCast_eq_mod 4).trans (by norm_num)
  rw [h₅, h₄]; ring

private abbrev π := Ideal.Quotient.mk relations

-- The quadratic relation is nontrivial: the square of the mixed generator does not vanish.
example : (π N) ^ 2 = (π L) ^ 2 * π M + π L * (π M) ^ 2 ∧ (π N) ^ 2 ≠ 0 := by
  let read : (Words ⧸ relations) →+* ℤ × P := integral.subtype.comp presentation.toRingHom
  have hi : Function.Injective read := Subtype.val_injective.comp presentation.injective
  have eL : read (π L) = (0, x ^ 2) := presentation_L
  have eM : read (π M) = (0, y ^ 2) := presentation_M
  have eN : read (π N) = (0, mixed) := presentation_N
  constructor
  · apply hi; rw [map_pow, map_add, map_mul, map_mul, map_pow, map_pow, eL, eM, eN]
    apply Prod.ext
    · change (0 : ℤ) ^ 2 = 0 ^ 2 * 0 + 0 * 0 ^ 2; ring
    · change mixed ^ 2 = (x ^ 2) ^ 2 * y ^ 2 + x ^ 2 * (y ^ 2) ^ 2
      rw [mixed, add_pow_char]; ring
  · intro h; have e := congrArg read h; rw [map_pow, eN, map_zero] at e
    have z : mixed ^ 2 = 0 := congrArg Prod.snd e
    have hm : mixed = 0 := by simpa using z
    have contradiction := (normal_zero 0 1).mp (by simp [hm]); exact one_ne_zero contradiction.2

-- Integral constants have not been reduced modulo two.
example : (2 : Words ⧸ relations) ≠ 0 := by
  let f := ((RingHom.fst ℤ P).comp integral.subtype).comp presentation.toRingHom
  intro h; have e := congrArg f h
  have hz : (2 : ℤ) = 0 := ((map_ofNat f 2).symm.trans e).trans (map_zero f)
  exact (by decide : (2 : ℤ) ≠ 0) hz

-- In the integral lift the differential on ij has opposite signs before reduction.
example : let ij : Co := ⟨0, 0, 0, 1⟩
    differential ij = ⟨0, -(2 * V), 2 * U, 0⟩ ∧ modTwo (half ij) = mixed := by
  intro ij; constructor
  · apply QuaternionAlgebra.ext <;> simp [ij, differential, half]
  · rw [half_read]; dsimp only [ij, modTwo]; simp only [map_zero, map_one, beta_form]; simp

-- Every mixed cocycle has a canonical square; a doubled copy is an actual coboundary.
example : ∃ q : Co, differential q = pack (⟨0, 2⟩ : IntegralNormal) := by
  apply (boundary_integral _).mpr; apply Subtype.ext; rw [cycleRead_apply]
  simp [aug, reduce, CharTwo.two_eq_zero (R := P)]

example (a b : Co) (h : modTwo a = modTwo b) : modTwo (half a) = modTwo (half b) := by
  rw [half_read, half_read, h]

-- The undoubled signed mixed cycle does not bound; its double does.
example : (⟨0, 1⟩ : IntegralNormal) ∉ boundaries ∧ (⟨0, 2⟩ : IntegralNormal) ∈ boundaries := by
  simp only [mem_boundaries, boundary_integral]
  constructor
  · intro h; have e := congrArg Subtype.val h; rw [cycleRead_apply] at e
    have hz : mixed = 0 := by simpa using congrArg Prod.snd e
    exact one_ne_zero ((normal_zero 0 1).mp (by simp [hz])).2
  · apply Subtype.ext; rw [cycleRead_apply]; simp [aug, reduce, CharTwo.two_eq_zero (R := P)]

-- Read a nontrivial signed representative through the cohomology quotient itself.
example : let c : IntegralNormal := ⟨MvPolynomial.C (-3), 1⟩
    (integralCohomology (Ideal.Quotient.mk boundaries c)).val = (-3, 1 + mixed) := by
  intro c; rw [integralCohomology_mk, show c = ⟨MvPolynomial.C (-3), 1⟩ from rfl, cycleRead_apply]
  have h : (-3 : K) = 1 := by decide
  have e : reduce (MvPolynomial.C (-3)) = 1 := by
    rw [reduce, MvPolynomial.map_C]; change MvPolynomial.C (-3 : K) = 1; rw [h, map_one]
  rw [e, map_one, one_pow, mul_one]; exact Prod.ext (constantCoeff_C ..) rfl

-- A nonhomogeneous cycle with unit constant is closed but cannot lie in the image.
example : beta (1 + mixed) = 0 ∧ ¬ ∃ g, beta g = 1 + mixed := by
  constructor
  · rw [map_add, beta_mixed, Derivation.map_one_eq_zero, zero_add]
  · intro h; have e := ((boundary_iff _).mp h).2
    simp [mixed, x, y] at e

-- The mod-two map kills twice an arbitrary signed cochain, not just twice a cocycle.
example (q : Co) : modTwo (2 • q) = 0 := (reduction_exact _).mpr ⟨q, rfl⟩
