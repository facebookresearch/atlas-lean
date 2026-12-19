/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MinimalAcceptingDNF
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset

example := (minimal_accepting_dnf (n := 3) (fun x => (0 : Fin 3) ∈ x) (fun h h0 => h h0)).1

-- A DNF with a negative literal computes a monotone function.
example : ∀ x : Finset (Fin 2), (0 ∈ x ↔ ({0,1} : Finset (Fin 2)) ⊆ x ∨
    (({0} : Finset (Fin 2)) ⊆ x ∧ Disjoint x {1})) := by decide
