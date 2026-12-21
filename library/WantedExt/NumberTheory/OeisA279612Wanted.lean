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
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Meta's notice covers integration and adaptation changes only.
The original upstream code retains its notices and license terms.
Mathematical-source prose is comparison evidence kept separately.
-/

module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Four squares with a power-of-four linear form

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1604.06723
* https://arxiv.org/abs/1701.05868
* https://doi.org/10.1016/j.jnt.2016.11.008
* https://oeis.org/A279612
* https://oeis.org/A279612/b279612.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_a279612_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/279612_07c9ecec.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/279612_07c9ecec.lean
-/

namespace MathlibExt.NumberTheory.OeisA279612Wanted

open Nat Int Finset

/-- The number of `(x, y, z, w)` in ℕ⁴ with `x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n` and
`x + 2 * y - 2 * z` a power of `4` in ℤ, `4 ^ 0 = 1` included (OEIS A279612). -/
def powerOfFourLinearFormRepresentationCount (n : ℕ) : ℕ :=
  let B := Nat.sqrt n
  let B_m := 3 * B + 1
  let M := Nat.log 4 B_m
  let powers_of_four : Finset ℕ :=
    (Finset.range (M + 1)).image fun k => 4 ^ k
  (Finset.range (B + 1)).sum fun x =>
  (Finset.range (B + 1)).sum fun y =>
  (Finset.range (B + 1)).sum fun z =>
  (Finset.range (B + 1)).sum fun w =>
    if x^2 + y^2 + z^2 + w^2 = n then
      let m_int : ℤ := (x : ℤ) + 2 * (y : ℤ) - 2 * (z : ℤ)
      if 0 < m_int then
        let m_nat : ℕ := m_int.toNat
        if m_nat ∈ powers_of_four then 1 else 0
      else 0
    else 0

/-- The sixteen bases of the source singleton families multiplied by powers of sixteen. -/
def Q : Finset ℕ := {1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127}

/-- The positivity clause of part (i) of Sun's conjecture in OEIS A279612:
`powerOfFourLinearFormRepresentationCount n > 0` for every `n > 0`. -/
def powerOfFourLinearFormUniversality : Prop :=
  ∀ n : ℕ, 0 < n → powerOfFourLinearFormRepresentationCount n > 0

/-- The positivity clause of part (i) of Sun's conjecture in OEIS A279612:
`powerOfFourLinearFormRepresentationCount n > 0` for every `n > 0`.

Moved from `OpenConjectures/NumberTheory/OeisA279612`. -/
public theorem_wanted powerOfFourLinearFormUniversality_holds : powerOfFourLinearFormUniversality

/-- The singleton clause of part (i) of Sun's conjecture in OEIS A279612: for every `n > 0`,
`powerOfFourLinearFormRepresentationCount n = 1` if and only if `n = 16 ^ k * q` for some `k` and
some `q ∈ Q`. -/
def powerOfFourLinearFormSingletonClassification : Prop :=
  ∀ n : ℕ, 0 < n → (powerOfFourLinearFormRepresentationCount n = 1 ↔ ∃ k q, q ∈ Q ∧ n = 16 ^ k *
  q)

/-- The singleton clause of part (i) of Sun's conjecture in OEIS A279612: for every `n > 0`,
`powerOfFourLinearFormRepresentationCount n = 1` if and only if `n = 16 ^ k * q` for some `k` and
some `q ∈ Q`.

Moved from `OpenConjectures/NumberTheory/OeisA279612`. -/
public theorem_wanted powerOfFourLinearFormSingletonClassification_holds : powerOfFourLinearFormSingletonClassification

end MathlibExt.NumberTheory.OeisA279612Wanted
