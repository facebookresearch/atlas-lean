/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Galois groups of random integer polynomials and van der Waerden's Conjecture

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.NumberTheory.VanDerWaerdenConjecture` — annals_van_der_waerden_conjecture (manifest `manifests/problems/annals_van_der_waerden_conjecture.toml`, rev 1, submitter David Ledvinka, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.NumberTheory.VanDerWaerdenConjectureWanted` namespace. Mathematical
statements are unchanged. Source: M. Bhargava, `Galois groups of random integer polynomials and van der Waerden's Conjecture`, Annals of Math, 201 (2) 2025. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2025-201-2-vanDerWaerdenConjecture.lean

In this file the wanted declaration has since been proved and the ProofWanted import removed.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.DegreesFourFive
public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.Cubic

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjectureWanted
/-!
# Main Statement from Galois groups of random integer polynomials and van der Waerden's Conjecture

We formalise the statement of the main result, and prove it, from:

M. Bhargava, "Galois groups of random integer polynomials and van der Waerden's Conjecture",
Annals of Mathematics 201 (2025), no. 2.

This proof uses ideas from the works above and makes no claim of independence or priority.
-/

set_option autoImplicit false

namespace vanDerWaerdenConjecture

open Function Polynomial Filter
open MathlibExt.NumberTheory.VanDerWaerdenConjecture

noncomputable section

/-- **Van der Waerden's conjecture (Bhargava).** For every natural number $n \ge 3$ there is a
constant $C$ such that $E_n(H) \le C H^{n-1}$ for all sufficiently large natural numbers $H$,
where $E_n(H)$ is the number of monic polynomials of degree $n$ with integer coefficients, all
non-leading coefficients of absolute value at most $H$, whose Galois group over $\mathbb{Q}$
has order less than $n!$.

The degree restriction is necessary: the statement is false for $n = 2$.

Source: M. Bhargava, `Galois groups of random integer polynomials and van der Waerden's Conjecture`, Annals of Math, 201 (2) 2025. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2025-201-2-vanDerWaerdenConjecture.lean Via leanprover/lean-eval@38361be, problem `annals_van_der_waerden_conjecture`.
-/
public theorem theorem_1 (n : ℕ) (hn : 3 ≤ n) :
    (fun H ↦ (E n H : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  by_cases h₇ : 7 ≤ n
  · exact Internal.high_degree n h₇
  by_cases h₆ : n = 6
  · subst n; exact Internal.Six.six
  by_cases h₃ : n = 3
  · subst n
    exact Internal.of_residual 3 le_rfl 0 0 0 0 (Internal.highPower 3)
      (by norm_num [Internal.highPower]) Internal.cubic_isBigO
  have hsmall : n ≤ 5 := by omega
  exact Internal.of_smallRemainder n hn (Internal.remaining_four_five n (by omega) hsmall)

end

end vanDerWaerdenConjecture

end MathlibExt.NumberTheory.VanDerWaerdenConjectureWanted
