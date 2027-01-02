/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PairedCertificates

namespace Cslib.Complexity

-- The inner pair and the third certificate may have different length bounds.
example {L M N : DecisionProblem} (hl : L ∈ NP) (hm : M ∈ NP) (hn : N ∈ NP) :
    (fun x => L x && M x && N x) ∈ NP :=
  and_mem_NP (and_mem_NP hl hm) hn

end Cslib.Complexity
