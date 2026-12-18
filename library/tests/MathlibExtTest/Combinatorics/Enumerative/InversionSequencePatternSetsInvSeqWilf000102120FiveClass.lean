/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf000102120FiveClass

/-!
# Tests for the three five-pattern inversion-sequence families

We specialize both equalities to length seven and derive the equivalence of the first and
third families at every length.

## References

* Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
  (2024), Article A76, Theorem 7.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace InversionSequencePatternSetsInvSeqWilf000102120FiveClass

open MetaMathlibExt

example :
    invSeqAvoidCount ({![0, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) 7 =
      invSeqAvoidCount ({![0, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) 7 :=
  congrFun invSeq_wilf_000_102_120_five_class.1 7

example :
    invSeqAvoidCount ({![0, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) 7 =
      invSeqAvoidCount ({![0, 0, 0], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) 7 :=
  congrFun invSeq_wilf_000_102_120_five_class.2 7

example (n : ℕ) :
    invSeqAvoidCount ({![0, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) n =
      invSeqAvoidCount ({![0, 0, 0], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) n :=
  congrFun (invSeq_wilf_000_102_120_five_class.1.trans
    invSeq_wilf_000_102_120_five_class.2) n

end InversionSequencePatternSetsInvSeqWilf000102120FiveClass
end MathlibExtTest.Combinatorics.Enumerative
