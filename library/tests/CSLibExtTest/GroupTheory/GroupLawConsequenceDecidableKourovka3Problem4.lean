/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted

example : ¬ lawConsequenceDecidable := lawConsequenceDecidable_refuted

example : ∃ fs, ¬ComputablePred (IsLawConsequence fs) :=
  not_forall.mp lawConsequenceDecidable_refuted

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted
