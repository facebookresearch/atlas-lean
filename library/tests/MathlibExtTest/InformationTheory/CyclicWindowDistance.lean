/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CyclicWindowDistance
import Mathlib.Tactic

/-! # Distance of cyclic window reads

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definition 5.2, p. 133; Proposition 5.15, p. 140; §5.2.4, Equation (5.5), p. 147, with Construction 5.21, p. 145. Vadhan defines symbolwise Hamming distance, proves a distance guarantee for field evaluations, and uses cyclic window reads of evaluation words. The sharp expansion law for window disagreements is derived here. -/

open MathlibExt.InformationTheory.CyclicWindowDistance Finset
namespace CyclicWindowDistanceTest

-- On six sites, adjacent discrepancies give only three bad length-two endpoints, whereas
-- two separated discrepancies give four. The first case deliberately wraps through zero.
private def rot : Equiv.Perm (ZMod 6) := Equiv.addRight 1
example : spread rot 1 ({5,0} : Finset (ZMod 6)) = {5,0,1} ∧
    spread rot 1 ({1,4} : Finset (ZMod 6)) = {1,2,4,5} := by decide +kernel
-- One orbit is needed: spreading on the identity permutation cannot enlarge the set.
example : spread (Equiv.refl (Fin 4)) 3 {0} = {0} := by decide +kernel
end CyclicWindowDistanceTest
