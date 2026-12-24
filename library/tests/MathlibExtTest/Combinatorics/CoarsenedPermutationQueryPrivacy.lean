/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CoarsenedPermutationQueryPrivacy
import Mathlib.Tactic

/-! # Safe partial disclosure of paired permutation queries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6, pp. 272–273; §6.1.1, Definition 6.2, p. 169. Vadhan asks for single-server privacy in replicated retrieval. This characterization concerns the two queries only and does not claim a database decoding algorithm or joint privacy from separate marginals. -/

open MathlibExt.Combinatorics.CoarsenedPermutationQueryPrivacy
namespace CoarsenedPermutationQueryPrivacyTest
-- Both the identity and the swap preserve a uniform second address. When the first
-- address is revealed, disclosing the actual second one separates the two requests.
private def p (b : Bool) : Equiv.Perm Bool := if b then Equiv.swap true false else Equiv.refl _
example : count p id false true true=1 ∧ count p id true true true=0 ∧
    count p (fun _ ↦ ()) true true ()=1 := by decide +kernel
end CoarsenedPermutationQueryPrivacyTest
