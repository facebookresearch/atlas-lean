/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SimultaneousPrimitiveGaussianAndEisensteinNorms
import Mathlib.Tactic

open MetaMathlibExt MetaMathlibExt.ElkiesTwoNorms

/-- info: 'MetaMathlibExt.simultaneous_primitive_gaussian_and_eisenstein_norms_through_4096' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MetaMathlibExt.simultaneous_primitive_gaussian_and_eisenstein_norms_through_4096

-- The split prime `13`: eight Gaussian and twelve Eisenstein primitive representations.
example : count false 13 = 8 ∧ count true 13 = 12 := by
  have h13 : (13 : ℕ).primeFactors = {13} := Nat.Prime.primeFactors (by norm_num)
  have hs : split 13 := by
    intro p hp; rw [h13, Finset.mem_singleton] at hp; subst hp; rfl
  have h := ((simultaneous_primitive_gaussian_and_eisenstein_norms_through_4096).1
    ⟨13, by norm_num⟩ (by norm_num)).2.1 hs
  simp only [h13, Finset.card_singleton, Prod.mk.injEq] at h
  omega

-- The non-split prime `5`: one of the two counts vanishes.
example : count false 5 = 0 ∨ count true 5 = 0 := by
  have h5 : (5 : ℕ).primeFactors = {5} := Nat.Prime.primeFactors (by norm_num)
  have hs : ¬ split 5 := by
    intro h; have := h 5 (by rw [h5]; exact Finset.mem_singleton_self 5); norm_num at this
  have h := ((simultaneous_primitive_gaussian_and_eisenstein_norms_through_4096).1
    ⟨5, by norm_num⟩ (by norm_num)).1
  have : ¬ (0 < count false 5 ∧ 0 < count true 5) := fun hc ↦ hs (h.mp hc)
  omega
