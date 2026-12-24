/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OverlappingTermScanCertificates
import Mathlib.Tactic

/-! # Cost certificates for ordered term inspection

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, Computational Problem 2.33 and Theorem 2.34, pp. 29–30. Vadhan assigns an input to its first satisfied term to avoid duplicate counting. Here the order itself is optimized for expected inspection cost, with arbitrary overlap. -/

open MathlibExt.Probability.OverlappingTermScanCertificates Finset
namespace OverlappingTermScanCertificatesTest
-- Two equal-cost terms on three tickets overlap on ticket one. The broader term first
-- costs four comparisons across the population, versus five when the narrow term is first.
private def E (b : Bool) : Finset (Fin 3) := if b then {0,1} else {1}
example : work univ E (fun _ ↦ 1) (fun _ ↦ 1) ∅ [true,false] = 4 ∧
    work univ E (fun _ ↦ 1) (fun _ ↦ 1) ∅ [false,true] = 5 := by
  have a : ((univ : Finset (Fin 3)) \ {0,1}).card = 1 := by decide +kernel
  have b : ((univ : Finset (Fin 3)) \ {1}).card = 2 := by decide +kernel
  norm_num [work,live,E,a,b]
end OverlappingTermScanCertificatesTest
