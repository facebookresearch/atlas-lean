/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding

@[expose] public section

namespace Cslib.Complexity

open MetaMathlibExt.ComplexityTheory

/-- **Polynomial-time optimization if $\mathsf P=\mathsf{NP}$.** Under that assumption, let
$f(x,y)$ be a polynomial-time computable natural-valued objective on pairs of binary strings,
with its value written in binary. There are polynomial-time algorithms which, given a string $x$
and a unary length $1^m$, respectively return the maximum of $f(x,y)$ over all length-$m$
strings and a length-$m$ string attaining that maximum. This includes $m=0$, where the empty
string is the sole candidate.

Source: B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
Theorem 16.3, pp. 505–506. -/
public theorem_wanted optimization_of_p_eq_np :
    P = NP → ∀ f : List Bool × List Bool → ℕ, IsPolyTime f →
      ∃ (opt : List Bool × List Bool → ℕ) (findOpt : List Bool × List Bool → List Bool),
        IsPolyTime opt ∧ IsPolyTime findOpt ∧ ∀ (x : List Bool) (m : ℕ),
          let input := (x, List.replicate m true)
          (findOpt input).length = m ∧ f (x, findOpt input) = opt input ∧
            ∀ y : List Bool, y.length = m → f (x, y) ≤ opt input

end Cslib.Complexity
