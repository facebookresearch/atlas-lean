/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The higher-dimensional Kakeya set conjecture
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Geometry.KakeyaHigherDimensionalWanted

open Metric

/-- Euclidean `n`-space. -/
abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A set is Kakeya if it contains a translated unit line segment in every direction. -/
def IsKakeya {n : ℕ} (S : Set (Point n)) : Prop :=
  ∀ v : Point n, ‖v‖ = 1 → ∃ a : Point n, affineSegment ℝ a (a + v) ⊆ S

/-- **The Kakeya conjecture in dimensions at least four.** The *Kakeya conjecture in dimensions
at least four* asserts that for every integer $n\geq4$, every compact set $S\subseteq\mathbb R^n$
that contains a closed unit segment $[a,a+v]$ for every unit vector $v$ has Hausdorff dimension
$n$.

**The source's claims beyond the statement above.** Wang and Zahl state the conjecture for Hausdorff
and Minkowski dimension: "A Kakeya set is a compact subset of $\mathbb{R}^n$ that contains a unit
line segment pointing in every direction. The Kakeya conjecture asserts that such sets must have
Hausdorff and Minkowski dimension $n$." (Abstract)

Source: H. Wang and J. Zahl, 'Sticky Kakeya sets and the sticky Kakeya conjecture', J. Amer.
Math. Soc. 39(2) (2026), 515–585, Section 1, first paragraph, https://doi.org/10.1090/jams/1067
(arXiv:2210.09581), which states the Kakeya set conjecture in ℝⁿ for every n. -/
def conjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ S : Set (Point n),
    IsCompact S → IsKakeya S → dimH S = n

/--
`conjecture` in full, as a statement: for every `n ≥ 4`, every compact set `S ⊆ ℝⁿ` that contains a
closed unit segment `[a, a + v]` for every unit vector `v` (`IsKakeya`) has Hausdorff dimension `n`.

Guth's Séminaire Bourbaki exposé no. 1251 (March 2026), p. 1251-02 (also arXiv:2604.03416v1,
3 April 2026, introduction), writes of the Kakeya conjecture for Hausdorff dimension: "In dimension
n ≥ 4, the conjecture is currently open."

Guth, Wang and Zahl (2027, §1; read in arXiv:2601.14411v2) write that the Kakeya set conjecture "was
recently proved in dimension three by the second and third authors in a sequence of papers", the
third of which is H. Wang and J. Zahl's arXiv:2502.17655v1 (24 February 2025, unrefereed); their own
streamlined proof gives (Remark 1.2, read in arXiv:2601.14411v2) that "every Besicovitch set in ℝ³
has Minkowski and Hausdorff dimension 3", where, in their Section 1, "A *Besicovitch set* is a
compact set `K ⊂ ℝⁿ` that contains a unit line segment pointing in every direction."

OpenAI's manuscript "Local smoothing for the Euclidean wave equation" (25 October 2026, released in
the openai/math repository, unrefereed) states in its Corollary 9.1, for `n ≥ 2`: "Every subset of
`ℝⁿ` containing a unit line segment in each direction has Hausdorff dimension `n`."

Source: H. Wang and J. Zahl, 'Sticky Kakeya sets and the sticky Kakeya conjecture', J. Amer. Math.
Soc. 39(2) (2026), 515–585, https://doi.org/10.1090/jams/1067 (arXiv:2210.09581), Section 1, first
paragraph; L. Guth, The Kakeya conjecture in ℝ³ [after Hong Wang and Joshua Zahl], Séminaire
Bourbaki, exposé no. 1251 (March 2026), p. 1251-02, https://www.bourbaki.fr/TEXTES/Exp1251-Guth.pdf
(also arXiv:2604.03416v1, 3 April 2026, introduction); L. Guth, H. Wang and J. Zahl, 'A streamlined
proof of the Kakeya set conjecture in ℝ³', Mathematika 73(1) (2027), e70138, §1 and Remark 1.2 (from
Theorem 1.1), https://doi.org/10.1112/mtk.70138 (arXiv:2601.14411v2); H. Wang and J. Zahl, Volume
estimates for unions of convex sets, and the Kakeya set conjecture in three dimensions,
arXiv:2502.17655v1 (24 February 2025), unrefereed; OpenAI, Local smoothing for the Euclidean wave
equation (manuscript, 25 October 2026), §1.1 and Corollary 9.1.

Sources: One of the sources given here is OpenAI's published material, which we have not read, so we have not checked the statement against it. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.KakeyaHigherDimensionalWanted
