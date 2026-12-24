/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix
public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.LinearChange

/-!
# Axis order under near-identity linear changes of coordinates

The target compares the total and axis orders of a holomorphic germ, asks for equality after
an arbitrarily small linear change, and includes a plane example with strict inequality before
the change. The distinguished coordinate comes first here, rather than last as in the source.
-/

open Topology

namespace MathlibExt.SeveralComplexVariables.holomorphicGerms

/-- **Realizing the order of a germ on an axis.** Let $n$ be a nonnegative integer and $f$ a
complex-valued holomorphic germ at the origin of $\mathbb C^{n+1}$ with $f(0)=0$, not identically
zero on any neighborhood of the origin. Index coordinates by $0,\ldots,n$ and let $e$ be the
first standard basis vector. There is a least nonnegative integer $d$ such that the degree-$d$
homogeneous part of the Taylor series of an analytic representative of $f$ at zero is nonzero.
Call $d$ the total order of $f$.

For a nonnegative integer $k$, a holomorphic germ in one complex variable $t$ has order $k$
when its Taylor coefficient of $t^k$ is nonzero and those of $t^j$ vanish for all integers
$0\le j<k$. If the slice $t\mapsto f(te)$ is a nonzero germ of order $k$, then $d\le k$.
For every neighborhood $U$ of the identity in the space of complex $(n+1)\times(n+1)$ matrices
with the entrywise topology, there is a complex linear automorphism $L$ of $\mathbb C^{n+1}$
with standard matrix in $U$ such that $t\mapsto f(L(te))$ has order $d$. This holds even if
the original slice is the zero germ, and includes the one-variable case $n=0$.

The inequality can be strict. For $x=(w,z)\in\mathbb C^2$ and $\varepsilon\in\mathbb C$, let
$P_\varepsilon$ be the Taylor series of $(z+\varepsilon w)^2+w^3$ at the origin.
Then $P_0$ has total order two and order three on the $w$-axis. For every real $\delta>0$
there is a parameter $\varepsilon$ with $0<|\varepsilon|<\delta$ for which $P_\varepsilon$
has order two on that axis.

Source: [Jiří Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §6.2, Definition 6.2.1
and hypotheses of Theorem 6.2.3, pp. 169–170; paragraphs before Exercise 6.2.5 and after
Exercise 6.2.8, p. 174)][lebl2026scv]. The source leaves the change for a zero slice as an
exercise and states the order comparison and attainment without proof. -/
theorem_wanted order_le_and_exists_isRegularInZ1_comapEquiv_near_one :
    (∀ (n : ℕ) (f : holomorphicGerms (n + 1)), f ≠ 0 → evalAtZero f = 0 →
      ∃ d : ℕ, IsLeast {j : ℕ | taylorHomogeneousPart (analyticRep f) j ≠ 0} d ∧
        (∀ k : ℕ, IsRegularInZ1 f k → d ≤ k) ∧
        ∀ U ∈ 𝓝 (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
          ∃ L : (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ),
            LinearMap.toMatrix' L.toLinearEquiv.toLinearMap ∈ U ∧
              IsRegularInZ1 (comapEquiv L f) d) ∧
    let P := fun ε : ℂ => taylorSeries (fun x : Fin 2 → ℂ => (x 1 + ε * x 0) ^ 2 + x 0 ^ 3)
    (P 0).order = 2 ∧ SeveralComplexVariables.IsRegularInZ1 (P 0) 3 ∧
      ∀ δ : ℝ, 0 < δ → ∃ ε : ℂ, ε ≠ 0 ∧ ‖ε‖ < δ ∧ SeveralComplexVariables.IsRegularInZ1 (P ε) 2

end MathlibExt.SeveralComplexVariables.holomorphicGerms
