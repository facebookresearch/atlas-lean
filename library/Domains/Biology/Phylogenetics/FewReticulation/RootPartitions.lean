/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.PackedCensus

/-!
# Subtotals for the root incidence fibre

The weighted census on the final slots is a sum over their four component choices.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks

open NormalFast

/-- The last unassigned source after fixing four root sources and a fifth component. -/
def terminalRow (x : ℕ) (e : S) :=
  sumSlots fun f => incidence x (owner none none none none e f)

/-- Census of the four assignments with their first five parent marks in the root component. -/
theorem rootTerminal : (terminalRow 1 none, terminalRow 1000000 none) =
    (129792, 30240057216034656007296000384000000) := by decide +kernel

/-- The two coordinates in the packed finite certificates are independent natural numbers. -/
theorem firstValue {a b c d : ℕ} (h : (a, b) = (c, d)) : a = c := (Prod.mk.inj h).1

/-- Extract the radix evaluation of a finite certificate. -/
theorem secondValue {a b c d : ℕ} (h : (a, b) = (c, d)) : b = d := (Prod.mk.inj h).2

/-- Combine a row of four values without reducing any of its already certified computations. -/
theorem slotSum {f : S → ℕ} {v a b c : ℕ} (hn : f none = v)
    (ha : f (some 0) = a) (hb : f (some 1) = b) (hc : f (some 2) = c) :
    ∑ i, f i = v + (a + b + c) := by
  rw [Fintype.sum_option, Fin.sum_univ_three]
  exact congrArg₂ Nat.add hn (congrArg₂ Nat.add (congrArg₂ Nat.add ha hb) hc)

end Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks
