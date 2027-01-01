/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Defs

/-!
# Maps with a Leibniz rule vanish on idempotents

Let `g : R → M` satisfy `g (a b) = a • g b + b • g a` (additivity is not needed), where `R` is a
monoid acting distributively on a cancellative additive commutative monoid `M`. Then `g e = 0` for
every idempotent `e` (from `g e = 2 e • g e`).

## Main declarations

* `IsIdempotentElem.map_eq_zero_of_leibniz`
-/

@[expose] public section

/-- A map `g : R → M` with `g (a * b) = a • g b + b • g a` vanishes on idempotents.
Here `R` is a monoid acting distributively on an additive commutative monoid `M` with
cancellation; a ring `R` with an `R`-module `M` is a special case. -/
theorem IsIdempotentElem.map_eq_zero_of_leibniz {R M : Type*} [Monoid R]
    [AddCancelCommMonoid M] [DistribMulAction R M]
    (g : R → M)
    (hg_mul : ∀ a b : R, g (a * b) = a • g b + b • g a)
    (e : R) (he : e * e = e) : g e = 0 := by
  have hg_ee : g (e * e) = e • g e + e • g e := hg_mul e e
  have key1 : g e = e • g e + e • g e := by rw [he] at hg_ee; exact hg_ee
  have hg_eee : g (e * e * e) = (e * e) • g e + e • g (e * e) := hg_mul (e * e) e
  have h1 : e * e * e = e := by rw [mul_assoc, he, he]
  have h2 : (e * e) • g e = e • g e := by rw [he]
  have h3 : e • g (e * e) = e • (e • g e + e • g e) := by rw [hg_ee]
  have h4 : e • (e • g e + e • g e) = e • g e + e • g e := by
    rw [smul_add]
    congr 1 <;> rw [← mul_smul e e (g e), he]
  have key2 : g e = e • g e + (e • g e + e • g e) := by
    rw [h1] at hg_eee
    rw [h2, h3, h4] at hg_eee
    exact hg_eee
  have h_eq : e • g e + e • g e = e • g e + (e • g e + e • g e) := key1.symm.trans key2
  have h_eg : e • g e = 0 := by
    have h := add_left_cancel h_eq
    have h6 : e • g e + 0 = e • g e + e • g e := by rw [add_zero]; exact h
    have h7 : (0 : M) = e • g e := add_left_cancel h6
    exact h7.symm
  rw [key1, h_eg, add_zero]
