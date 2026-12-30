/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.PathwidthChordalDominoDefs

/-!
# NP membership for pathwidth of chordal dominoes

Source:
T. Kloks, D. Kratsch and H. Müller, "Dominoes", Graph-Theoretic Concepts in Computer Science
(WG '94), Lecture Notes in Computer Science 903 (1995), 106-120, doi:10.1007/3-540-59071-4_41;
technical report version: Computing Science Note 94/12, Eindhoven University of Technology
(1994).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalDomino

/-- **PATHWIDTH OF CHORDAL DOMINOES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted pathwidthChordalDomino_mem_NP :
    pathwidthChordalDominoDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalDomino
