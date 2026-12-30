/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeHardness

/-!
# DOMINATING SET on $(C_3, \ldots, C_8, H, X_{85}, K_{1,4})$-free graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14Free

/-- **DOMINATING SET on $(C_3, \ldots, C_8, H, X_{85}, K_{1,4})$-free graphs is NP-complete.**
The input specifies a size bound `K` with `1 ≤ K ≤ n` for a graph on `n` vertices. The bitstring
decision problem belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), p. 190, problem [GT2] DOMINATING SET. I. E. Zverovich
and O. I. Zverovich, "Independent domination in hereditary classes", Theoretical Computer
Science 352 (2006), 215-225, doi:10.1016/j.tcs.2005.10.049. ISGCI, *Information System on Graph
Classes and their Inclusions*, class `gc_529` ((C_4,C_5,C_6,C_7,C_8,H,X_85,triangle)-free ∩
K_1,4-free), problem Domination: NP-complete (Zverovich and Zverovich 2006); small graphs `H`
and `X_85` as defined at https://www.graphclasses.org/smallgraphs.html. -/
public theorem dominatingSetGirthNineHX85K14Free_npComplete :
    Cslib.Complexity.NPComplete dominatingSetGirthNineHX85K14FreeDec :=
  Cslib.Complexity.NPComplete.mk dominatingSetGirthNineHX85K14Free_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_dominatingSetGirthNineHX85K14Free)

end MetaMathlibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14Free
