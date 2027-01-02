/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Basic

public section

namespace WantedExt.FieldTheory.ArtinSchreierMapWanted

/-- **The Artin–Schreier map.** For a field $K$ of prime characteristic $p$, the additive
map $\wp_K : K \to K$ is defined by $\wp_K(x) = x^p - x$. Its image is denoted by
$\wp_K(K)$. For each $a \in K$, the Artin–Schreier equation $\wp_K(x) = a$ has associated
polynomial $P_a(X) = X^p - X - a$ in $K[X]$.

Sources: K. Conrad, [*Linear Independence of Characters*]
(https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf), §5, paragraph preceding
Theorem 5.13, p. 14, and paragraph after Example 5.16, p. 15; The Stacks Project,
*Fields*, [§9.25, opening paragraph (Tag 09I7)]
(https://stacks.math.columbia.edu/tag/09I7), revision
58aa52616ac4dd2abbe09658e4f090f126371076. -/
public def_wanted artinSchreierMap (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] :
    {data : (K →+ K) × Set K × (K → Polynomial K) //
      (∀ x : K, data.1 x = x ^ p - x) ∧
      data.2.1 = Set.range data.1 ∧
      ∀ a : K, data.2.2 a = Polynomial.X ^ p - Polynomial.X - Polynomial.C a}

end WantedExt.FieldTheory.ArtinSchreierMapWanted
