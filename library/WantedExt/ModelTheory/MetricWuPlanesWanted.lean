/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ModelTheory.MetricWuPlanes

/-!
# Metric Wu planes and ordered origami planes: wanted statements

`WuPlane.WuStructure.IsMetricWuPlane.isMidpoint_unique` is proved in
`MathlibExt.ModelTheory.MetricWuPlanes`. One statement about the structures defined there
remains wanted below:

* the real plane $\Pi_\mathbb{R}$ is an ordered origami plane.

`MathlibExt.ModelTheory.MetricWuPlanesSymmetricLine` proves `exists_isSymmetricLine` for any input
line and any non-isotropic axis of reflection.
-/

@[expose] public section

namespace WuPlane

/-- **The real plane is an ordered origami plane, as a statement to prove.** The real plane
$\Pi_\mathbb{R}$ (the plane over $\mathbb{R}$ with strict betweenness) is an ordered origami
plane.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in *Dick de
Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and F. Yang),
Outstanding Contributions to Logic, Springer, 2024, pp. 353–377, doi:10.1007/978-3-031-47921-2_12;
read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>: Section 9 ((H*5), (H*6), the
relation Closer, Definitions 10–12 and Theorem 8 (i)). The source does not prove it with the
corrected schema: its Theorem 8 (i) (p. 27) gives the conclusion for the coordinate plane over every
Vieta field (by its Definition 11, p. 26, a Euclidean field all of whose elements have cube roots;
$\mathbb{R}$ is one), but that theorem is stated for (InfLines) as the source prints it, and for its
own reading of (H*6), both of which the definition of ordered origami planes corrects. -/
public theorem_wanted realPlane_isOrderedOrigamiPlane : realPlane.IsOrderedOrigamiPlane

end WuPlane
