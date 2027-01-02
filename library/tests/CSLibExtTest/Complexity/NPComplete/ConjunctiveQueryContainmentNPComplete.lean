/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConjunctiveQueryContainmentNPComplete

/-!
# CONJUNCTIVE QUERY CONTAINMENT is NP-complete: tests
-/

namespace CSLibExtTest.Complexity.NPComplete.ConjunctiveQueryContainmentNPComplete

open MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryContainment

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    conjunctiveQueryContainmentDec :=
  conjunctiveQueryContainment_npComplete

-- The same statement with the complexity library's NP-completeness predicate.
example : Cslib.Complexity.NPComplete conjunctiveQueryContainmentDec :=
  conjunctiveQueryContainment_npComplete

example : Cslib.Complexity.NPHard conjunctiveQueryContainmentDec :=
  conjunctiveQueryContainment_npComplete.2

end CSLibExtTest.Complexity.NPComplete.ConjunctiveQueryContainmentNPComplete
