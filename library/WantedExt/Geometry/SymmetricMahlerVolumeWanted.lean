/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The symmetric Mahler volume conjecture
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.Convex.HannerPolytope
public import MathlibExt.Analysis.Convex.OriginSymmetric
public import MathlibExt.Analysis.InnerProductSpace.PolarSet
public import MathlibExt.Geometry.SymmetricMahlerVolume.AmbientSpace
public import MathlibExt.Geometry.SymmetricMahlerVolumeHannerEqualityConjectureHolds
public import Batteries.Util.ProofWanted

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Geometry.SymmetricMahlerVolumeWanted

/--
The statement that for every `n > 0` and every compact convex `K ⊆ ℝⁿ` (`EuclideanSpace ℝ (Fin n)`)
with `0` in its interior and `x ∈ K ↔ -x ∈ K` for every `x`,
`4 ^ n ≤ n! * volume K * volume (polarSet K)` in `ℝ≥0∞`, where
`polarSet K = {y | ∀ x ∈ K, ⟪x, y⟫_ℝ ≤ 1}` and `volume` is Lebesgue measure.

Fradelizi, Meyer and Zvavitch (2023; arXiv v1) state this inequality, with equality exactly for
Hanner polytopes, as their Conjecture 2, and write (§1) that "to find the exact lower bounds is
still an open conjecture".

They write (§1) that "Mahler gave exact lower bounds for P(K) for n = 2 both in the general case and
in the centrally symmetric case", citing Mahler (1938) and Mahler (1939), and present (§1;
attributed in §3.5) "a very recent solution for symmetric 3-dimensional bodies", due to Iriyeh and
Shibata (2020).

OpenAI, The symmetric Mahler conjecture and its equality cases, OpenAI Math Release preprint
(22 September 2026, github.com/openai/math), claims a proof in every dimension; it is unrefereed.

Source: M. Fradelizi, M. Meyer and A. Zvavitch, Volume product, in Harmonic Analysis and Convexity,
De Gruyter (2023), 163–222, doi:10.1515/9783110775389-005 (quoted from arXiv:2301.06131v1); K.
Mahler, Ein Minimalproblem für konvexe Polygone, Mathematica (Zutphen) B 7 (1938), 118–127, and Ein
Übertragungsprinzip für konvexe Körper, Časopis Pěst. Mat. Fys. 68 (1939), no. 3, 93–102,
doi:10.21136/CPMF.1939.109441, as cited by Fradelizi, Meyer and Zvavitch; H. Iriyeh and M. Shibata,
Symmetric Mahler's conjecture for the volume product in the 3-dimensional case, Duke Math. J. 169
(2020), no. 6, 1077–1134, doi:10.1215/00127094-2019-0072.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted
