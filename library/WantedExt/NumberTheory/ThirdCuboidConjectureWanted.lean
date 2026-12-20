/-
Copyright 2025 The Formal Conjectures Authors.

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
Meta's notice applies only to the integration and adaptation changes: closed
proposition targets, source-supported domain repairs, names, imports and tests.
The original notices and license terms above retain their original scope.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Int.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Irreducibility of cuboid polynomials

Ruslan Sharipov, Perfect cuboids and irreducible polynomials,
https://arxiv.org/abs/1108.5348v1, Conjectures5.2 and5.3, formulas5.13 and5.1.
The coefficient ring is ℤ. Parameters of the second family are positive coprime
naturals, cast into ℤ; the third family uses integers and a joint gcd of one,
with exactly the source's excluded special cases. In the third family, the
parameter c below is the paper's u, and is not an edge or diagonal.

Conjecture 5.1 is not stated here. The unrelated Euler-brick
helpers and the duplicate third-target alias are omitted. These definitions
supply no irreducibility proof. Full source bibliography and original credits,
including the inherited spelling of the author's name, are in SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15480):

* https://arxiv.org/abs/2510.11768
* https://en.wikipedia.org/w/index.php?oldid=1363084020
* https://en.wikipedia.org/wiki/Euler_brick
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Isolated/EulerBrick.cuboidThree.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Sources/Wikipedia/EulerBrick.lean
* https://github.com/google-deepmind/formal-conjectures/blob/34c93bbad127a9a5354b9d53478d338eb65edb88/FormalConjectures/Wikipedia/EulerBrick.lean#L1804
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/Wikipedia/EulerBrick.lean
* https://math.stackexchange.com/questions/2264401/euler-bricks-and-the-4th-dimension
-/

namespace MathlibExt.NumberTheory.ThirdCuboidConjectureWanted

open Polynomial

/-- Sharipov's second cuboid polynomial Q in formula5.13, with integer coefficients. -/
noncomputable def secondCuboidPolynomial (a b : ℤ) : Polynomial ℤ :=
  X ^ 10 + C ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2)) * X ^ 8
    + C ((b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8)) * X ^ 6
    - C (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6
    + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8))
    * X ^ 4 - C (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2))
    * X ^ 2 - C (b ^ 10 * a ^ 10)

/-- Sharipov's Conjecture 5.2: for coprime positive naturals a ≠ b, `secondCuboidPolynomial a b`
is irreducible in ℤ[X]. -/
def second_cuboid_polynomial_irreducible : Prop :=
  ∀ a b : ℕ, a.Coprime b → 0 < a → 0 < b → a ≠ b →
    Irreducible (secondCuboidPolynomial a b)

/-- Sharipov's Conjecture 5.2: for coprime positive naturals a ≠ b, `secondCuboidPolynomial a b`
is irreducible in ℤ[X].

Moved from `OpenConjectures/NumberTheory/ThirdCuboidConjecture`. -/
public theorem_wanted second_cuboid_polynomial_irreducible_holds : second_cuboid_polynomial_irreducible

/-- Sharipov's third cuboid polynomial P in formula5.1; c denotes the source's u. -/
noncomputable def thirdCuboidPolynomial (a b c : ℤ) : Polynomial ℤ :=
  X ^ 12 + C (6 * c ^ 2 - 2 * a ^ 2 - 2 * b ^ 2) * X ^ 10
    + C (c ^ 4 + b ^ 4 + a ^ 4 + 4 * a ^ 2 * c ^ 2 + 4 * b ^ 2 * c ^ 2 - 12 * b ^ 2 * a ^ 2)
    * X ^ 8 + C (6 * a ^ 4 * c ^ 2 + 6 * c ^ 2 * b ^ 4 - 8 * a ^ 2 * b ^ 2 * c ^ 2
    - 2 * c ^ 4 * a ^ 2 - 2 * c ^ 4 * b ^ 2 - 2 * a ^ 4 * b ^ 2 - 2 * b ^ 4 * a ^ 2)
    * X ^ 6 + C (4 * c ^ 2 * b ^ 4 * a ^ 2 + 4 * a ^ 4 * c ^ 2 * b ^ 2
    - 12 * c ^ 4 * a ^ 2 * b ^ 2 + c ^ 4 * a ^ 4 + c ^ 4 * b ^ 4 + a ^ 4 * b ^ 4) * X ^ 4
    + C (6 * a ^ 4 * c ^ 2 * b ^ 4 - 2 * c ^ 4 * a ^ 4 * b ^ 2 - 2 * c ^ 4 * a ^ 2 * b ^ 4)
    * X ^ 2 + C (c ^ 4 * a ^ 4 * b ^ 4)

/-- Sharipov's Conjecture 5.3: for positive integers a, b, c with gcd(a, b, c) = 1, a ≠ b, b ≠ c,
c ≠ a, bc ≠ a² and ac ≠ b², `thirdCuboidPolynomial a b c` is irreducible in ℤ[X]. -/
def third_cuboid_polynomial_irreducible : Prop :=
  ∀ a b c : ℤ, Int.gcd a (Int.gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 →
      Irreducible (thirdCuboidPolynomial a b c)

/-- Sharipov's Conjecture 5.3: for positive integers a, b, c with gcd(a, b, c) = 1, a ≠ b, b ≠ c,
c ≠ a, bc ≠ a² and ac ≠ b², `thirdCuboidPolynomial a b c` is irreducible in ℤ[X].

Moved from `OpenConjectures/NumberTheory/ThirdCuboidConjecture`. -/
public theorem_wanted third_cuboid_polynomial_irreducible_holds : third_cuboid_polynomial_irreducible

end MathlibExt.NumberTheory.ThirdCuboidConjectureWanted
