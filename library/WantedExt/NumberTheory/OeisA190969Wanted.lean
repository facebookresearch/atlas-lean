/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Apache License, Version 2.0; original third-party terms are retained in
NOTICE.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers only adaptation and integration changes.
Original upstream code retains its original notice and license above.
-/

module

/-
# Recurrence supercongruences

Reference-guided adaptation of the upstream Formal Conjectures statements.
Mathematical source: https://oeis.org/A190969. Targets below are propositions, with no proofs claimed.

Original mathematical references and credits:


OEIS entry credits: _Vladimir Joseph Stephan Orlovsky_, May 24 2011
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA190969Wanted

/-- a(0) = 0, a(1) = 1 and a(n + 2) = 5a(n + 1) − 8a(n): the sequence OEIS A190969. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 5 * a (n + 1) - 8 * a n

/-- a(n + 2) = 5a(n + 1) − 8a(n) for every n. -/
theorem a_succ_succ (n : ℕ) : a (n + 2) = 5 * a (n + 1) - 8 * a n := rfl

/-- ∑_{k<p} a(4k) C(2k,k)³ ((−4096)^k)⁻¹ in `ZMod (p^e)`, with `ZMod`'s inverse. For an odd prime p
the power is a unit (`denominator_isUnit`), so this is the reduction modulo p^e of the rational sum
∑_{k<p} a(4k) C(2k,k)³/(−4096)^k. -/
def modularSum (p e : ℕ) : ZMod (p ^ e) :=
  ∑ k ∈ Finset.range p,
    (a (4 * k) : ZMod (p ^ e)) * (Nat.choose (2 * k) k : ZMod (p ^ e)) ^ 3 *
      (((-4096 : ℤ) : ZMod (p ^ e)) ^ k)⁻¹

/-- For a prime p ≠ 2 and all e and k, (−4096)^k is a unit in `ZMod (p^e)`. -/
theorem denominator_isUnit (p e k : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    IsUnit (((-4096 : ℤ) : ZMod (p ^ e)) ^ k) := by
  have htwo : ¬ p ∣ 2 := fun h =>
    hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hcop : Nat.Coprime 4096 (p ^ e) := by
    simpa using (hp.coprime_pow_of_not_dvd htwo).pow_left 12
  have hunit : IsUnit ((4096 : ℕ) : ZMod (p ^ e)) :=
    (ZMod.isUnit_iff_coprime 4096 (p ^ e)).mpr hcop
  have hneg : IsUnit ((-4096 : ℤ) : ZMod (p ^ e)) := by
    simpa using hunit.neg
  exact hneg.pow k

/-- Zhi-Wei Sun, March 13, 2013: the first, modulo-square, claim: for every odd prime p,
`modularSum p 2 = 0`, that is, ∑_{k<p} a(4k) C(2k,k)³/(−4096)^k ≡ 0 (mod p²). -/
def squareModulusCongruence : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → modularSum p 2 = 0

/-- Zhi-Wei Sun, March 13, 2013: the first, modulo-square, claim: for every odd prime p,
`modularSum p 2 = 0`, that is, ∑_{k<p} a(4k) C(2k,k)³/(−4096)^k ≡ 0 (mod p²).

Moved from `OpenConjectures/NumberTheory/OeisA190969`. -/
public theorem_wanted squareModulusCongruence_holds : squareModulusCongruence

/-- Zhi-Wei Sun, March 13, 2013: the separate modulo-cube claim in the three specified residue
classes: for every odd prime p ≡ 1, 2 or 4 (mod 7), `modularSum p 3 = 0`, that is, the same sum is ≡
0 (mod p³). -/
def cubeModulusCongruence : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    p % 7 ∈ ({1, 2, 4} : Set ℕ) → modularSum p 3 = 0

/-- Zhi-Wei Sun, March 13, 2013: the separate modulo-cube claim in the three specified residue
classes: for every odd prime p ≡ 1, 2 or 4 (mod 7), `modularSum p 3 = 0`, that is, the same sum is ≡
0 (mod p³).

Moved from `OpenConjectures/NumberTheory/OeisA190969`. -/
public theorem_wanted cubeModulusCongruence_holds : cubeModulusCongruence

end MathlibExt.NumberTheory.OeisA190969Wanted
