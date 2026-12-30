/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Undirected ST-connectivity is in L (Reingold)

Source:
O. Reingold, "Undirected connectivity in log-space", Journal of the ACM 55 (2008), 1-24 (STOC
2005).
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.UndirectedConnectivity
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes


@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.USTCONInL

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-!
# Undirected ST-connectivity is in L (Reingold)

Undirected `s-t` connectivity is in deterministic logarithmic space. The instance is a vertex
count, an undirected edge list, and distinguished `s, t`; the question is whether some
undirected path joins `s` to `t`. The proof is Reingold's log-space algorithm via the zig-zag
product.
-/

/-- **Undirected ST-connectivity is in L (Reingold).** The undirected $s$-$t$ connectivity
decision problem lies in the class $\mathsf{L}$ of decision problems decidable in deterministic
logarithmic space.

Source: O. Reingold, "Undirected
connectivity in log-space", Journal of the ACM 55 (2008), 1-24 (STOC 2005). -/
public theorem_wanted ustcon_in_l :
    ustconDec ∈ LogSpace

end MetaMathlibExt.Complexity.KeyTheorems.USTCONInL
