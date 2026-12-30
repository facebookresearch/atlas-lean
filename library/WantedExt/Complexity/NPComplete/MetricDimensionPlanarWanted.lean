/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SAT reduction target for METRIC DIMENSION on planar graphs

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT61] METRIC DIMENSION;
J. Díaz, O. Pottonen, M. Serna and E. J. van Leeuwen, "Complexity of metric dimension on planar
graphs", Journal of Computer and System Sciences 83(1) (2017), 132-158,
doi:10.1016/j.jcss.2016.06.006 (arXiv:1107.2256), Theorem 3.6.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.MetricDimensionPlanarMemNP

public section

namespace MetaMathlibExt.Complexity.NPComplete.MetricDimensionPlanar

/-!
# SAT reduction target for METRIC DIMENSION on planar graphs

The problem asks whether a connected planar simple graph on `n` vertices has a resolving set
of at most `K` vertices, where `0 < K ≤ n`. Malformed bitstrings are no-instances.

`CSLibExt.Complexity.NPComplete.MetricDimensionPlanarMemNP` defines the decision problem and
proves `metricDimensionPlanar_mem_NP`. This module asks for the polynomial-time many-one
reduction from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SAT reduces to METRIC DIMENSION on planar graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT61]; Díaz, Pottonen, Serna and
van Leeuwen (2017), Theorem 3.6. -/
public theorem_wanted satDec_polyManyOneRed_metricDimensionPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec metricDimensionPlanarDec

end MetaMathlibExt.Complexity.NPComplete.MetricDimensionPlanar
