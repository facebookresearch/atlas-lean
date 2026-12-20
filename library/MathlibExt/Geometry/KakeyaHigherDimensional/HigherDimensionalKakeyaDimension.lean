/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set

namespace OpenProblem32

/-- A set in Euclidean `n`-space is Kakeya when it contains a closed unit line
segment parallel to every direction. -/
def IsKakeya (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
    ∃ x : EuclideanSpace ℝ (Fin n), segment ℝ x (x + v) ⊆ K

/-- The statement that, for every `n`, every Kakeya set in Euclidean `n`-space (`IsKakeya`, with
no compactness or measurability assumption) has Hausdorff dimension `n`.

Keleti and Máthé proved this form of the Kakeya conjecture equivalent to its form for compact sets
(their Theorem 1.1, stated for every `n`); in their §1.1 (read in arXiv:2203.15731v3, 17 July 2023)
they write: "We will say that a subset of `ℝⁿ` is a *Besicovitch set* if it contains a unit line
segment in every direction. The *Kakeya conjecture* is the statement that every Besicovitch set has
Hausdorff dimension `n`. This trivially holds for `n = 1`, known to be true for `n = 2` (Davies [4])
and open for `n ≥ 3`." Guth, Wang and Zahl (2027, §1; read in arXiv:2601.14411v2) write that the
Kakeya set conjecture "was recently proved in dimension three by the second and third authors in a
sequence of papers", the third of which is H. Wang and J. Zahl's arXiv:2502.17655v1
(24 February 2025, unrefereed); their own streamlined proof gives (Remark 1.2, read in
arXiv:2601.14411v2) that "every Besicovitch set in ℝ³ has Minkowski and Hausdorff dimension 3",
where, in their Section 1, "A *Besicovitch set* is a compact set `K ⊂ ℝⁿ` that contains a unit line
segment pointing in every direction." Theorem 1.1 of Keleti and Máthé with n = 3, together with
Guth, Wang and Zahl's Remark 1.2 (Mathematika 2027), gives the statement for n = 3. Guth's Séminaire
Bourbaki exposé no. 1251 (March 2026), p. 1251-02 (also arXiv:2604.03416v1, 3 April 2026,
introduction), writes of the Kakeya conjecture for Hausdorff dimension: "In dimension n ≥ 4, the
conjecture is currently open." OpenAI's manuscript "Local smoothing for the Euclidean wave equation"
(25 October 2026, released in the openai/math repository, unrefereed) states in its Corollary 9.1,
for `n ≥ 2`: "Every subset of `ℝⁿ` containing a unit line segment in each direction has Hausdorff
dimension `n`."

Source: T. Keleti and A. Máthé, Equivalences between different forms of the Kakeya conjecture and
duality of Hausdorff and packing dimensions for additive complements, Israel J. Math., accepted
25 March 2025, in press, https://wrap.warwick.ac.uk/196450/ (arXiv:2203.15731v3, abstract, §1 and
Theorem 1.1); R. O. Davies, Some remarks on the Kakeya problem, Proc. Cambridge Philos. Soc. 69
(1971), 417–421, https://doi.org/10.1017/S0305004100046867; L. Guth, H. Wang and J. Zahl, 'A
streamlined proof of the Kakeya set conjecture in ℝ³', Mathematika 73(1) (2027), e70138, §1 and
Remark 1.2 (from Theorem 1.1), https://doi.org/10.1112/mtk.70138 (arXiv:2601.14411v2); H. Wang and
J. Zahl, Volume estimates for unions of convex sets, and the Kakeya set conjecture in three
dimensions, arXiv:2502.17655v1 (24 February 2025), unrefereed; L. Guth, The Kakeya conjecture in ℝ³
[after Hong Wang and Joshua Zahl], Séminaire Bourbaki, exposé no. 1251 (March 2026), p. 1251-02,
https://www.bourbaki.fr/TEXTES/Exp1251-Guth.pdf (also arXiv:2604.03416v1, 3 April 2026,
introduction); OpenAI, Local smoothing for the Euclidean wave equation (manuscript,
25 October 2026), Corollary 9.1. -/
def statement : Prop :=
  ∀ n : ℕ, ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      IsKakeya n K → dimH K = (n : ENNReal)

end OpenProblem32
