/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Combinatorics/LorentzianPolynomials.lean` (leanprover/lean-eval, revision 38361be):
the statement and docstring of `theorem_2_25` from the Annals Challenge formalization of
Brändén and Huh's *Lorentzian polynomials*, submitted to lean-eval by Justus Springer.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Copyright 2026 Lean FRO, LLC.
Authors: Justus Springer (lean-eval submission).

ATLAS placed the statement in its present namespace. The statement and its docstring moved here
unchanged from `WantedExt/Combinatorics/LorentzianPolynomialsWanted.lean`, which re-exports it.
-/

module

public import MathlibExt.Combinatorics.Lorentzian.ClosureSubset
public import MathlibExt.Combinatorics.Lorentzian.NuijHomotopy

/-!
# Lorentzian polynomials are the limits of strictly Lorentzian polynomials

Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020), Theorem 2.25: for `n ≥ 1`,
the closure of the set `Ŀ n d` of strictly Lorentzian polynomials is the set `L n d` of Lorentzian
polynomials. One inclusion is `closure_strict_subset_L`; the other is
`mem_closure_strict_of_mem_L` (Theorem 2.13), whose proof uses that the operators `1 + θ wᵢ ∂ⱼ`
preserve `L n d` (`shiftOpH_mem_L`, Proposition 2.7).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianPolynomialsWanted

set_option autoImplicit false

namespace LorentzianPolynomials

open MathlibExt.Combinatorics.Lorentzian

/--
**Lorentzian polynomials as the closure of strictly Lorentzian polynomials.** For all natural
numbers $n \ge 1$ and $d$, the closure of the set $\mathring{L}^d_n$ of strictly Lorentzian
polynomials of degree $d$ in $n$ variables, taken in the space $H^d_n$ of homogeneous polynomials
of degree $d$ in $\mathbb{R}[w_1, \dots, w_n]$ with the Euclidean topology on coefficients, is the
set $L^d_n$ of Lorentzian polynomials of degree $d$ in $n$ variables.

The paper (Theorem 2.25) allows $n = 0$, but the statement fails for $n = 0$ and $d = 2$: the
$0 \times 0$ Hessian of a polynomial cannot have a positive eigenvalue, so $\mathring{L}^2_0$ is
empty, while $L^2_0 = S^2_0$ contains the zero polynomial, which is homogeneous of degree $2$.

Source: P. Brändén and J. Huh, `Lorentzian polynomials`, Annals of Math, 192 (3) 2020. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2020-192-3-LorentzianPolynomials.lean Via leanprover/lean-eval@38361be, problem `annals_lorentzian_polynomials`.
-/
public theorem theorem_2_25 (n d : ℕ) (hn : 0 < n) : closure (Ŀ n d) = L n d :=
  (closure_strict_subset_L d).antisymm fun _ hf => mem_closure_strict_of_mem_L hn hf

end LorentzianPolynomials

end MathlibExt.Combinatorics.LorentzianPolynomialsWanted
