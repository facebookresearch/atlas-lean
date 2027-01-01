/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Defs

/-!
# The uniform rarity question for large pinned distance fibers

For a finite set `P` of points of a metric space and points `x`, `y`, the pinned distance fiber
of `y` at the pin `x` is the set of points of `P` other than `x` at the distance of `y` from `x`;
`pinnedFiberCard P x y` is its size. For `n` points of the Euclidean plane and `s > 0`,
`largeFiberPairDensity n s` is the largest proportion, over sets of `n` points, of the ordered
pairs of distinct points whose fiber has at least `n ^ s` points. The uniform rarity question
(`UniformRarityOfLargePinnedFibers`) asks whether this proportion tends to `0` as `n → ∞`, for
every fixed `s > 0`. These are the definitions of OpenAI's preprint "The weak pinned planar
distance theorem" (23 September 2026), Section 1.

The question is not asserted here; compare Erdős Problem 604, the pinned distance problem.

Sources:
* OpenAI, "The weak pinned planar distance theorem", preprint, 23 September 2026, Section 1 (the
  definitions of `k_P(x, y)` and `F_n(s)`), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-weak-pinned-planar-distance-theorem-September-23-2026/paper.pdf>;
  an unrefereed preprint.
* T. F. Bloom, *Erdős Problems*, Problem 604, <https://www.erdosproblems.com/604>.
-/

@[expose] public section

open Filter Topology
open scoped Finset

namespace MathlibExt.Geometry.LargePinnedDistanceFibers

open Classical in
/-- **Size of a pinned distance fiber.** For a finite set $P$ of points of a metric space and
points $x, y$, $k_P(x, y) = \#\{z \in P \setminus \{x\} : d(z, x) = d(y, x)\}$, the number of
points of $P$ other than $x$ at the distance of $y$ from $x$. For distinct $x, y \in P$ the count
includes $y$ itself.

Source: OpenAI, "The weak pinned planar distance theorem", preprint, 23 September 2026, Section 1,
for points of a finite planar set; an unrefereed preprint.

Sources: The only source given for this statement is OpenAI's published material (OpenAI, "The weak pinned planar distance theorem", 23 September 2026), which we have not read; we have not checked the statement against a source. -/
noncomputable def pinnedFiberCard {X : Type*} [MetricSpace X] (P : Finset X) (x y : X) : ℕ :=
  #((P.erase x).filter fun z => dist z x = dist y x)

open Classical in
/-- **Proportion of ordered pairs in large pinned distance fibers.** For a natural number $n$ and
a real number $s$,
$$F_n(s) = \sup_{P \subset \mathbb R^2,\ |P| = n}
  \frac{\#\{(x, y) \in P^2 : x \ne y,\ k_P(x, y) \ge n^s\}}{n(n-1)},$$
the supremum over all sets $P$ of $n$ points of the Euclidean plane, where $k_P(x, y)$ is the
number of points of $P$ other than $x$ at the distance of $y$ from $x$ (`pinnedFiberCard`). For
$n \ge 2$ each quotient lies in $[0, 1]$. For $n < 2$ the denominator $n(n-1)$ is $0$, and the
convention $a / 0 = 0$ makes $F_n(s) = 0$.

Source: OpenAI, "The weak pinned planar distance theorem", preprint, 23 September 2026, Section 1,
for $n \ge 2$ and $s > 0$; an unrefereed preprint.

Sources: The only source given for this statement is OpenAI's published material (OpenAI, "The weak pinned planar distance theorem", 23 September 2026), which we have not read; we have not checked the statement against a source. -/
noncomputable def largeFiberPairDensity (n : ℕ) (s : ℝ) : ℝ :=
  ⨆ P : {P : Finset (EuclideanSpace ℝ (Fin 2)) // #P = n},
    (#(P.1.offDiag.filter fun p => (n : ℝ) ^ s ≤ pinnedFiberCard P.1 p.1 p.2) : ℝ) /
      ((n : ℝ) * ((n : ℝ) - 1))

/-- **The uniform rarity question for large pinned distance fibers.** For a finite set $P$ of
points of the Euclidean plane and distinct $x, y \in P$, let $k_P(x, y)$ be the number of points
of $P$ other than $x$ at the distance of $y$ from $x$ (`pinnedFiberCard`), and for $n \ge 2$ and
$s > 0$ let $F_n(s)$ be the supremum, over all sets $P$ of $n$ points of the plane, of the
proportion of the $n(n-1)$ ordered pairs $(x, y)$ of distinct points of $P$ with
$k_P(x, y) \ge n^s$ (`largeFiberPairDensity`). This is the assertion that $F_n(s) \to 0$ as
$n \to \infty$ for every fixed $s > 0$; the uniform rarity question for large pinned distance
fibers asks whether it holds.

Source: introduced here, in the terms of the definitions of OpenAI, "The weak pinned planar
distance theorem", preprint, 23 September 2026, Section 1 (an unrefereed preprint).

Sources: The only source given for this statement is OpenAI's published material (OpenAI, "The weak pinned planar distance theorem", 23 September 2026), which we have not read; we have not checked the statement against a source. -/
def UniformRarityOfLargePinnedFibers : Prop :=
  ∀ s : ℝ, 0 < s → Tendsto (fun n : ℕ => largeFiberPairDensity n s) atTop (𝓝 0)

end MathlibExt.Geometry.LargePinnedDistanceFibers
