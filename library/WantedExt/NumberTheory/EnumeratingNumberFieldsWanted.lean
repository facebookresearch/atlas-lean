/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Enumerating number fields

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.NumberTheory.EnumeratingNumberFields` — annals_enumerating_number_fields (manifest `manifests/problems/annals_enumerating_number_fields.toml`, rev 1, submitter Thomas Browning, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.NumberTheory.EnumeratingNumberFieldsWanted` namespace. Mathematical
statements are unchanged, except that `theorem_2` adds an explicit
`Finite (NumberFieldOfBoundedDiscriminantUpToIsomorphism n H)` conjunct:
upstream's bare `Nat.card` bound is vacuous for an infinite type, while
finiteness is part of Couveignes' theorem. Source: J.-M. Couveignes, `Enumerating number fields`, Annals of Math, 192 (2) 2020. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2020-192-2-EnumeratingNumberFields.lean
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import MathlibExt.NumberTheory.EnumeratingNumberFieldsTheorem1

@[expose] public section

namespace MathlibExt.NumberTheory.EnumeratingNumberFieldsWanted
/-!
# Main Statements from Enumerating number fields

We formalise the statements of the main results from J.-M. Couveignes,
`Enumerating number fields`, Annals of Math, 192 (2) 2020.
-/

set_option autoImplicit false

namespace EnumeratingNumberFields

open AlgebraicGeometry Module NumberField Real Scheme

section theorem_1

noncomputable section

variable {r : ℕ} (E : Fin r → MvPolynomial (Fin r) ℚ)

end

end theorem_1

section theorem_2

/-- **Isomorphism of number fields with bounded discriminant.** For natural numbers $n$ and $H$,
two number fields $K$ and $L$ of degree $n$ over $\mathbb{Q}$, each with discriminant of absolute
value at most $H$, are related when there exists a ring isomorphism from $K$ to $L$. -/
def NumberFieldOfBoundedDiscriminant.iso (n H : ℕ) (K L : NumberFieldOfBoundedDiscriminant n H) :=
  Nonempty (K ≃+* L)

/-- **Isomorphism classes of number fields with bounded discriminant.** For natural numbers $n$
and $H$, the quotient of the type of number fields of degree $n$ over $\mathbb{Q}$ whose
discriminant has absolute value at most $H$ by the relation of being isomorphic as rings. -/
def NumberFieldOfBoundedDiscriminantUpToIsomorphism (n H : ℕ) :=
  Quot (NumberFieldOfBoundedDiscriminant.iso n H)

/-- **Couveignes: counting number fields with bounded discriminant.** There is a positive integer
$Q$ such that for all natural numbers $n \ge Q$ and $H \ge 1$, there are only finitely many
isomorphism classes of number fields of degree $n$ over $\mathbb{Q}$ whose discriminant has
absolute value at most $H$, and their number is at most $n^{Q n (\log n)^3} H^{Q (\log n)^3}$.

Source: J.-M. Couveignes, `Enumerating number fields`, Annals of Math, 192 (2) 2020. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2020-192-2-EnumeratingNumberFields.lean Via leanprover/lean-eval@38361be, problem `annals_enumerating_number_fields`.
-/
public theorem_wanted theorem_2 : ∃ Q > 0, ∀ n ≥ Q, ∀ H ≥ 1,
    Finite (NumberFieldOfBoundedDiscriminantUpToIsomorphism n H) ∧
    (Nat.card (NumberFieldOfBoundedDiscriminantUpToIsomorphism n H) : ℝ) ≤
      n ^ (Q * n * log n ^ 3) * H ^ (Q * log n ^ 3)

end theorem_2

end EnumeratingNumberFields

end MathlibExt.NumberTheory.EnumeratingNumberFieldsWanted
