/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProtocolOrbitSymmetrization
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example {G R : Type} [Group G] [Fintype G] [Fintype R] [Nonempty R]
    (p : PublicCoinProtocol G G R) (h : G → Bool) :=
  protocol_orbit_symmetrization (G := G) (fun x y : G => h (x⁻¹*y))
    (by intro g x y; simp [smul_eq_mul,mul_assoc]) p
