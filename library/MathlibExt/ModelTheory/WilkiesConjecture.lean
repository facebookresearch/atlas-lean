/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Wilkie's conjecture for Pfaffian structures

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.ModelTheory.WilkiesConjecture` —
annals_wilkies_conjecture (manifest `manifests/problems/annals_wilkies_conjecture.toml`,
rev 1, submitter Justus Springer, Mathias Stout, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.ModelTheory.WilkiesConjectureWanted` namespace. Mathematical statements are unchanged, except in `degreeHeightLE`, where the lean-eval source's `IsIntegral ℚ` coordinate condition is replaced by `IsAlgebraic ℚ` (an equivalent reformulation over the field `ℚ`), and `corollary_1` adds an explicit finiteness conjunct, since `Nat.card` alone does not assert finiteness. Source: G. Binyamini, D. Novikov, and B. Zak, `Wilkie's conjecture for Pfaffian structures`, Annals of Math, 199 (2) 2024. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2024-199-2-WilkiesConjecture.lean
The definitions have since been moved to a separate module and the theorem proved.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.TraceComplement

/-!
# Wilkie's conjecture for the real exponential field

For a set `X` definable in the real exponential field, `corollary_1` gives a real polynomial `f` in
two variables such that, for all natural numbers `g` and `H`, the points of the transcendental part
of `X` with algebraic coordinates, degree at most `g` and height at most `H` are finite in number,
at most `f (g, log H)`. The notions used in the statement are defined in
`MathlibExt.ModelTheory.WilkiesConjecture.Definitions`.

`corollary_1` is Corollary 1 of the source.

Source: G. Binyamini, D. Novikov, and B. Zak, `Wilkie's conjecture for Pfaffian structures`, Annals of Math, 199 (2) 2024. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2024-199-2-WilkiesConjecture.lean Via leanprover/lean-eval@38361be, problem `annals_wilkies_conjecture`.

Wilkie's conjecture was proved by G. Binyamini, D. Novikov and B. Zak (2022). This proof uses ideas
from the work above and makes no claim of independence or priority. The estimate in one variable and
the interpolation step are ideas of Binyamini, Novikov and Zak.
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture

open MathlibExt.ModelTheory.WilkiesConjecture.Internal

variable {n : ℕ}

local notation "ℝⁿ" => Fin n → ℝ

/-- **Wilkie's conjecture for the real exponential field.** Let $X \subseteq \mathbb{R}^n$ be
definable in $\mathbb{R}_{\exp}$. Then there is a polynomial $f$ in two variables with real
coefficients such that the following holds for all natural numbers $g$ and $H$. Let
$X^{\mathrm{trans}}(g, H)$ be the set of points $x = (x_1, \dots, x_n)$ of the transcendental part
$X^{\mathrm{trans}}$ of $X$ whose coordinates are all algebraic over $\mathbb{Q}$, such that the
field $\mathbb{Q}(x) = \mathbb{Q}(x_1, \dots, x_n)$ satisfies $[\mathbb{Q}(x) : \mathbb{Q}] \le g$
and the height $H(x)$ of $x$, the maximum of the absolute multiplicative Weil heights of
$x_1, \dots, x_n$ (taken to be $0$ when $n = 0$), satisfies $H(x) \le H$. Then
$X^{\mathrm{trans}}(g, H)$ is finite and has at most $f(g, \log H)$ elements, where $\log 0$ is
taken to be $0$.

This is Corollary 1 of the source.

Source: G. Binyamini, D. Novikov, and B. Zak, `Wilkie's conjecture for Pfaffian structures`, Annals of Math, 199 (2) 2024. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2024-199-2-WilkiesConjecture.lean Via leanprover/lean-eval@38361be, problem `annals_wilkies_conjecture`.
-/
public theorem corollary_1 (X : Set ℝⁿ) (h : IsRExpDefinable X) :
    ∃ f : MvPolynomial (Fin 2) ℝ, ∀ (g H : ℕ),
      (degreeHeightLE (transPart X) g H).Finite ∧
        Nat.card (degreeHeightLE (transPart X) g H) ≤ f.eval ![(g : ℝ), Real.log H] :=
  corollary_1_of_polylogBound X (polylog_of_traceComplement traceComplement h)

end MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
