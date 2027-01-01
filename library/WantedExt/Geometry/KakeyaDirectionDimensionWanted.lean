/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The general Kakeya dimension conjecture: dim E ≥ dim D + 1

Oberwolfach Reports, Report 25/2023 (DOI 10.4171/OWR/2023/25).

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-13750336-006`), CC BY 4.0.
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Geometry.KakeyaDirectionDimensionWanted

/-- The set of directions (unit vectors) in which `E` contains a unit line segment. -/
def segmentDirections {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ‖v‖ = 1 ∧ ∃ a : EuclideanSpace ℝ (Fin n), affineSegment ℝ a (a + v) ⊆ E}

/-- Oberwolfach Report 25/2023 (general Kakeya dimension conjecture): if `E ⊆ ℝⁿ` contains a unit
segment in every direction of a nonempty set `D`, then `dim_H E ≥ dim_H D + 1`. -/
def conjecture : Prop :=
  ∀ (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))), (segmentDirections E).Nonempty →
    dimH (segmentDirections E) + 1 ≤ dimH E

/--
`conjecture` in full, as a statement: for every `n` and every `E ⊆ ℝⁿ` whose set
`segmentDirections E` of unit-segment directions is nonempty,
`dimH (segmentDirections E) + 1 ≤ dimH E`.

Keleti and Máthé's General Kakeya conjecture (Conjecture 1.3) is this inequality for line segments
of any length. They write that "[t]he equivalence of Conjecture 1.3 and the Kakeya conjecture
actually follows from" their Theorem 1.4: "For every n ≥ 2 there exist a compact Besicovitch set B ⊂
ℝⁿ and a closed set F ⊂ ℝⁿ that contains a line in every direction such that dimH B = dimH F and the
following holds. If E is an arbitrary subset of ℝⁿ and D is a non-empty set of directions such that
E contains a line segment in every direction of D, then dimH E ≥ dimH B − (n − 1 − dimH D)." Keleti
and Máthé (§1.1; read in arXiv:2203.15731v3, 17 July 2023), calling a set that "contains a unit line
segment in every direction" a Besicovitch set, write: "The *Kakeya conjecture* is the statement that
every Besicovitch set has Hausdorff dimension $n$. This trivially holds for $n = 1$, known to be
true for $n = 2$ (Davies [4]) and open for $n \ge 3$." Guth, Wang and Zahl (2027, §1; read in
arXiv:2601.14411v2) write that the Kakeya set conjecture "was recently proved in dimension three by
the second and third authors in a sequence of papers", the third of which is H. Wang and J. Zahl's
arXiv:2502.17655v1 (24 February 2025, unrefereed); their own streamlined proof gives (Remark 1.2,
read in arXiv:2601.14411v2) that "every Besicovitch set in ℝ³ has Minkowski and Hausdorff dimension
3", where, in their Section 1, "A *Besicovitch set* is a compact set `K ⊂ ℝⁿ` that contains a unit
line segment pointing in every direction." Theorem 1.4 of Keleti and Máthé with n = 3, together with
Guth, Wang and Zahl's Remark 1.2 (Mathematika 2027), gives the statement for n = 3. Guth's Séminaire
Bourbaki exposé no. 1251 (March 2026), p. 1251-02 (also arXiv:2604.03416v1, 3 April 2026,
introduction), writes of the Kakeya conjecture for Hausdorff dimension: "In dimension n ≥ 4, the
conjecture is currently open." OpenAI's manuscript "Local smoothing for the Euclidean wave equation"
(25 October 2026, released in the openai/math repository, unrefereed) states in its Corollary 9.1,
for $n \ge 2$: "Every subset of $\mathbb{R}^n$ containing a unit line segment in each direction has
Hausdorff dimension $n$."

Source: Oberwolfach Report 25/2023, p. 1421 (General Kakeya Conjecture),
https://doi.org/10.4171/OWR/2023/25; T. Keleti and A. Máthé, Equivalences between different
forms of the Kakeya conjecture and duality of Hausdorff and packing dimensions for additive
complements, Israel J. Math., accepted 25 March 2025, in press, https://wrap.warwick.ac.uk/196450/
(arXiv:2203.15731v3, §1: Conjecture 1.3 and Theorem 1.4); R. O. Davies, Some remarks on the
Kakeya problem, Proc. Cambridge Philos. Soc. 69 (1971), 417–421,
https://doi.org/10.1017/S0305004100046867;
L. Guth, H. Wang and J. Zahl, 'A streamlined proof of the Kakeya set conjecture in ℝ³',
Mathematika 73(1) (2027), e70138, Remark 1.2 (from Theorem 1.1), https://doi.org/10.1112/mtk.70138
(arXiv:2601.14411); H. Wang and J. Zahl, Volume estimates for unions of convex sets, and the Kakeya
set conjecture in three dimensions, arXiv:2502.17655v1 (24 February 2025), unrefereed; L. Guth, The
Kakeya conjecture in ℝ³ [after Hong Wang and Joshua Zahl], Séminaire Bourbaki, exposé no. 1251
(March 2026), p. 1251-02, https://www.bourbaki.fr/TEXTES/Exp1251-Guth.pdf (also arXiv:2604.03416v1,
3 April 2026, introduction); OpenAI, Local smoothing for the Euclidean wave equation (manuscript,
25 October 2026), Corollary 9.1.

Sources: One of the sources given here is OpenAI's published material, which we have not read, so we have not checked the statement against it. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.KakeyaDirectionDimensionWanted
