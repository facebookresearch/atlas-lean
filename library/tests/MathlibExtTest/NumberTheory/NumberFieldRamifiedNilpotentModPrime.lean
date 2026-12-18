/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberFieldRamifiedNilpotentModPrime

open NumberField MetaMathlibExt

example (K : Type*) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (h : ∃ P : Ideal (𝓞 K), P ≠ ⊥ ∧ P.IsPrime ∧ P ^ 2 ∣ Ideal.span {(p : 𝓞 K)}) :
    ∃ x : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}, x ≠ 0 ∧ IsNilpotent x :=
  (number_field_ramified_iff_nilpotent_mod_prime K p hp).mp h
