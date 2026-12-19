/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Allocating a shared process's emissions between two products

Conservation of an allocated total under every share in `[0, 1]`, and the fact that
conservation alone does not determine the share.
-/

@[expose] public section

namespace Domains.Chemistry.ProcessEmissionsAllocation

/-- For one fixed process activity with real total emissions `E`, any real allocation share `p`
assigns `p * E` to the first useful output and `(1 - p) * E` to the second. These are allocated
totals for the same activity, not emissions per output unit. Their sum equals `E`, every share
`q ∈ [0, 1]` conserves `E`, and there exists a distinct `q ∈ [0, 1]` (`q ≠ p`) that also conserves
`E`, so conservation alone cannot select the share. The physical allocation model assumes `E ≥ 0`
and `p ∈ [0, 1]`; the algebraic extension to arbitrary real `E, p` (keeping the witness
`q ∈ [0, 1]`) is derived here. The case `E = 0` is included; distinct shares need not give
distinct allocated totals.

Source: WRI and WBCSD, *Product Life Cycle Accounting and Reporting Standard* (2011),
§9.2, Tables 9.1–9.2, and Box 9.1, Figures 9.3–9.4, p. 68,
https://ghgprotocol.org/sites/default/files/standards/Product-Life-Cycle-Accounting-Reporting-Standard_041613.pdf.
The standard gives the allocation methods and the 60/40 and 30/70 examples. It does not prove
the identity for every real share in [0, 1] or the existence of a different share with the
same total. -/
theorem process_emissions_allocation (E p : ℝ) :
    let first : ℝ := p * E
    let second : ℝ := (1 - p) * E
    first + second = E ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 → q * E + (1 - q) * E = E) ∧
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q ≠ p ∧ q * E + (1 - q) * E = E := by
  intro first second
  have key : ∀ q : ℝ, q * E + (1 - q) * E = E := fun q => by ring
  refine ⟨key p, fun q _ _ => key q, ?_⟩
  by_cases h : p = 0
  · exact ⟨1, zero_le_one, le_rfl, by rw [h]; exact one_ne_zero, key 1⟩
  · exact ⟨0, le_rfl, zero_le_one, fun h0 => h h0.symm, key 0⟩

end Domains.Chemistry.ProcessEmissionsAllocation
