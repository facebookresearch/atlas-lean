/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CompositeAffineProbeResolution
import Mathlib.Tactic

/-! # Resolution of two probes of a modular affine table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan uses labelled affine evaluations over a field. The composite-modulus slope ambiguity and exact additional-query criterion are proved here. -/

open MathlibExt.Combinatorics.CompositeAffineProbeResolution
namespace CompositeAffineProbeResolutionTest
-- Modulo six the slopes zero and three agree at offsets zero and two but disagree at one.
example : address 6 0 1 0=address 6 3 1 0 ∧ address 6 0 1 2=address 6 3 1 2 ∧
    address 6 0 1 1≠address 6 3 1 1 := by decide
end CompositeAffineProbeResolutionTest
