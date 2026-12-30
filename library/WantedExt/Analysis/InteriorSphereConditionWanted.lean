/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall

@[expose] public section

open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted

namespace WantedExt.Analysis.InteriorSphereConditionWanted

/-- **Interior sphere condition at a boundary point.** Let $n$ be a natural number,
let $\Omega \subseteq \mathbb{R}^n$ be open, and let $p \in \partial\Omega$.
The interior sphere condition at $p$ is the proposition that there exist a centre
$c \in \mathbb{R}^n$ and a radius $r > 0$ such that the Euclidean open ball
$B(c,r)$ satisfies $B(c,r) \subseteq \Omega$ and $p \in \partial B(c,r)$.

Sources: Miles Wheeler, *MA40203: Theory of Partial Differential Equations*,
University of Bath, 9 May 2025 edition, §2.5, Definition 2.25,
https://www.mileshwheeler.com/ma40203/sec-domain.html#def-intball;
G. Sweers, *Maximum principles, a start*, revision marked 2000, §2, footnote 2
to Theorem 2.7, printed p. 5,
https://www.mi.uni-koeln.de/~gsweers/pdf/maxprinc.pdf#page=5. -/
public def_wanted InteriorSphereCondition (n : ℕ) (Ω : Set (Rn n))
    (hΩ : IsOpen Ω) (p : Rn n) (hp : p ∈ frontier Ω) :
    { P : Prop // P ↔
      ∃ (c : Rn n) (r : ℝ), 0 < r ∧ Metric.ball c r ⊆ Ω ∧
        p ∈ frontier (Metric.ball c r) }

end WantedExt.Analysis.InteriorSphereConditionWanted
