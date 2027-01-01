/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Limit
import MathlibExt.Analysis.TwoPhaseSquare.Rectangle

/-!
# Failure of optimal two-phase design on a square

This proof only refutes universal existence. It does not use or establish the characterization
for smooth domains mentioned in the problem's source credit. It uses the open square of side
`π`, the area of the high-gradient region as budget, and conductivities tending to one.
-/

namespace MathlibExt.Analysis.TwoPhaseEigenvalueOptimalDesignOWR12180Problem001Wanted

open MathlibExt.Analysis.TwoPhaseSquare

/--
Resolved false: Casado-Díaz proved that for a smooth, simply connected bounded domain `Ω ⊆ ℝ^N` with
connected boundary the problem has a solution if and only if `Ω` is a ball, so a smooth non-ball
such domain, for instance an open ellipse in `ℝ²`, has no optimal `A` for any `0 < κ < |Ω|` and
`0 < α < β`. Source: A. Laurain (with C. Conca and R. Mahadevan), in Mini-Workshop: Geometries,
Shapes and Topologies in PDE-based Applications, Oberwolfach Reports 9 (2012),
no. 4 (Report 57/2012), pp. 3407-3408, DOI 10.4171/OWR/2012/57; resolution: J. Casado-Díaz, A
characterization result for the existence of a two-phase material minimizing the first eigenvalue,
Ann. Inst. H. Poincaré C Anal. Non Linéaire 34 (2017), no. 5, 1215-1226, DOI
10.1016/j.anihpc.2016.09.006, abstract: for 0 < α < β, 0 < κ < |Ω| and Ω ⊂ ℝ^N smooth, simply
connected and with connected boundary, minimizing the first eigenvalue of u ∈ H¹₀(Ω) ↦ -div((αχ_ω +
β(1 - χ_ω))∇u) over measurable ω with |ω| ≤ κ has a solution if and only if Ω is a ball; an earlier
paper of the author shows that the problem has no solution in general,
https://www.sciencedirect.com/science/article/pii/S0294144916300695.
-/
public theorem twoPhaseOptimalDesignExists_refuted : ¬ twoPhaseOptimalDesignExists := by
  intro hex
  obtain ⟨f, G, hfg, hf, hG⟩ := sine_pair
  obtain ⟨φ, hφ, hneg⟩ := rectangle_curl hG
  exact hneg.ne (high_curl hex hf hG hfg φ hφ)

end MathlibExt.Analysis.TwoPhaseEigenvalueOptimalDesignOWR12180Problem001Wanted
