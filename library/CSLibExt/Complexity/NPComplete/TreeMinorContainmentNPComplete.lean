/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreeMinorContainmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreeMinorContainmentHardness
import CSLibExt.Complexity.NPComplete.TreeMinorContainmentMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # TREE MINOR CONTAINMENT is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.TreeMinorContainment

/-- **TREE MINOR CONTAINMENT is NP-complete.** Given two trees `G` and `H`, deciding whether `H`
is a minor of `G` is in NP. Every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Source: J. Matoušek and R. Thomas, "On the complexity of finding iso- and other morphisms for
partial k-trees", Discrete Mathematics 108 (1992), 343-364, doi:10.1016/0012-365X(92)90687-B
(minor containment is NP-complete even when both graphs are trees of bounded diameter). T. Gima,
S. Kumabe, K. Kurita, Y. Okada and Y. Otachi, "Dichotomies for tree minor containment with
structural parameters", in *WALCOM: Algorithms and Computation*, Lecture Notes in Computer
Science 14549, Springer (2024), 392-405, doi:10.1007/978-981-97-0566-5_28 (arXiv:2311.03225,
Section 1, records the result of Matoušek and Thomas). D. S. Johnson, "The NP-completeness
column: an ongoing guide", J. Algorithms 8 (1987), 285-303, doi:10.1016/0196-6774(87)90043-5,
Section 1 (MINOR CONTAINMENT remains NP-complete when both graphs are trees, citing P. D.
Seymour and P. W. Shor, private communications (1987)). -/
public theorem treeMinorContainment_npComplete :
    Cslib.Complexity.NPComplete treeMinorContainmentDec :=
  Cslib.Complexity.NPComplete.mk treeMinorContainment_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_treeMinorContainment)

end MetaMathlibExt.Complexity.NPComplete.TreeMinorContainment
