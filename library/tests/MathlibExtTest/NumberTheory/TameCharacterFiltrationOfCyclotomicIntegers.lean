/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TameCharacterFiltrationOfCyclotomicIntegers

open PadicInt IsCyclotomicExtension MetaMathlibExt

example [Fact (Nat.Prime 5)] (K : Type*) [Field K] [CharZero K]
    [Algebra ℤ_[5] K] [Algebra ℚ_[5] K]
    [IsScalarTower ℤ_[5] ℚ_[5] K] [IsCyclotomicExtension {5} ℚ_[5] K]
    (z : K) (hz : IsPrimitiveRoot z 5) (π : Algebra.adjoin ℤ_[5] {z})
    (hp : π ^ 4 = -5)
    (hu : ∃ y : Algebra.adjoin ℤ_[5] {z}, z - 1 = π.val + π.val ^ 2 * y.val) :
    ∃ (w : (ZMod 5)ˣ →* ℤ_[5]) (s : (ZMod 5)ˣ → K ≃ₐ[ℚ_[5]] K), ∀ j : Fin 4,
      {x : K | ∃ y : Algebra.adjoin ℤ_[5] {z}, x =
        (∑ a : (ZMod 5)ˣ, algebraMap ℤ_[5] K ((w a)^(4-j.val))*s a ((π^7*y):K))/4} =
      {x : K | ∃ v : ℤ_[5], x = algebraMap ℤ_[5] K v*(5:K)^(![2,2,2,1] j:ℕ)*π.val^j.val} := by
  obtain ⟨w,s,_,_,h,_,_,_,_⟩ :=
    the_tame_character_projections_of_every_uniformizer_power_in_a_prime_cyclotomic_field
      5 K z hz π hp hu
  refine ⟨w,s,?_⟩; intro j
  have e : (7/4 + if j.val<7%4 then 1 else 0 : ℕ) = ![2,2,2,1] j :=
    (by decide : ∀ j : Fin 4, (7/4 + if j.val<7%4 then 1 else 0 : ℕ) = ![2,2,2,1] j) j
  have H := h 7 j.val j.isLt
  simpa only [show 5-1=4 by decide, e, Nat.cast_ofNat, Subalgebra.coe_mul, Subalgebra.coe_pow]
    using H

example (j : Fin 4) : 4*(![2,2,2,1] j:ℕ)+j.val = ![8,9,10,7] j := by revert j; decide
