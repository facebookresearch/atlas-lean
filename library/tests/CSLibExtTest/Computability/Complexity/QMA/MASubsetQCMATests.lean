/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.MASubsetQCMA

/-!
# Tests: MA ⊆ QCMA ⊆ QMA
-/

@[expose] public section

namespace Cslib.QCMAWanted.MASubsetQCMATests

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA

#print axioms ma_subset_qcma_subset_qma_wanted

/-- The two inclusions compose: a language in MA, read as a promise problem, is in QMA. -/
example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem) (hL : L ∈ MA) :
    QMAPromise (langOf L) (langOf L)ᶜ :=
  ma_subset_qcma_subset_qma_wanted.2 _ _ (ma_subset_qcma_subset_qma_wanted.1 L hL)

end Cslib.QCMAWanted.MASubsetQCMATests
