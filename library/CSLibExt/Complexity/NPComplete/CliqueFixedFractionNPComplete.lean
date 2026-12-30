/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CliqueFixedFractionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CliqueFixedFractionHardness
import CSLibExt.Complexity.NPComplete.CliqueFixedFractionMemNP

/-!
# CLIQUE of linear size for a fixed fraction $0 < p/q < 1$ is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueFixedFraction

/-- For any fixed natural numbers $p$ and $q$ with $0 < p < q$, deciding whether an $n$-vertex
graph has a clique of size at least $pn/q$ is NP-complete.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE, comment. -/
public theorem cliqueFixedFraction_npComplete (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    Cslib.Complexity.NPComplete (cliqueFixedFractionDec p q) :=
  Cslib.Complexity.NPComplete.mk (cliqueFixedFraction_mem_NP p q hp hpq)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_cliqueFixedFraction p q hp hpq))

end MetaMathlibExt.Complexity.NPComplete.CliqueFixedFraction
