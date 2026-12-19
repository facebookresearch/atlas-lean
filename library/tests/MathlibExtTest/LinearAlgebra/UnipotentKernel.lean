/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.UnipotentKernel
public import Mathlib.Data.Rat.Init

/-!
# Tests for kernels of powers of a unipotent endomorphism

A vector fixed by a power of a unipotent endomorphism in characteristic zero is fixed by it, and
a unipotent endomorphism of finite order is the identity.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.UnipotentKernel

/-- A vector fixed by `g ^ n`, `n ≠ 0`, is fixed by a unipotent `g`. -/
example {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (g : Module.End K V) (hg : IsNilpotent (g - 1)) (n : ℕ) (hn : n ≠ 0) (v : V)
    (hv : (g ^ n) v = v) : g v = v := by
  have h : v ∈ LinearMap.ker (g ^ n - 1) := by simp [hv]
  rw [Module.End.ker_pow_sub_one_eq_ker_sub_one_of_isNilpotent hg hn] at h
  simpa [sub_eq_zero] using h

/-- Over `ℚ`, with `n = 2`. -/
example {V : Type*} [AddCommGroup V] [Module ℚ V] (g : Module.End ℚ V)
    (hg : IsNilpotent (g - 1)) :
    LinearMap.ker (g ^ 2 - 1) = LinearMap.ker (g - 1) :=
  Module.End.ker_pow_sub_one_eq_ker_sub_one_of_isNilpotent hg two_ne_zero

/-- A unipotent endomorphism of finite order is the identity. -/
example {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (g : Module.End K V) (hg : IsNilpotent (g - 1)) (n : ℕ) (hn : n ≠ 0) (h : g ^ n = 1) :
    g = 1 :=
  Module.End.eq_one_of_isNilpotent_sub_one_of_pow_eq_one hg hn h

/-- An involution `g` of a `ℚ`-vector space with `(g - 1) ^ 2 = 0` is the identity. -/
example {V : Type*} [AddCommGroup V] [Module ℚ V] (g : Module.End ℚ V)
    (hg : (g - 1) ^ 2 = 0) (h : g ^ 2 = 1) : g = 1 :=
  Module.End.eq_one_of_isNilpotent_sub_one_of_pow_eq_one ⟨2, hg⟩ two_ne_zero h

end MathlibExtTest.LinearAlgebra.UnipotentKernel
