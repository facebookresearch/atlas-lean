/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.DickeProductOverlap

noncomputable section
open PhyslibExt.QuantumInfo.DickeProductOverlap
namespace PhyslibExtTest.QuantumInfo.DickeProductOverlap

/-- Attainable squared overlaps, allowing each site its own normalized complex ket. -/
private abbrev values (n k : ℕ) (hk : k ≤ n) := Set.range fun v : Fin n → Ket Qubit ↦
  ‖Braket.dot (dicke n k hk) (productKet v)‖ ^ 2

-- A single zero among three bits is the bit-flipped W state; the ordinary W state
-- has two zeros. Both have maximum squared overlap 4/9, not 2/3.
example : IsGreatest (values 3 1 (by decide)) (4 / 9) := by
  convert (maximum_overlap 3 1 (by decide) (by decide)).1 using 1; norm_num [Nat.choose]
example : IsGreatest (values 3 2 (by decide)) (4 / 9) := by
  convert (maximum_overlap 3 2 (by decide) (by decide)).1 using 1; norm_num [Nat.choose]

-- One zero on two sites is a Bell ket. The balanced four-site layer has six terms.
example : IsGreatest (values 2 1 (by decide)) (1 / 2) := by
  convert (maximum_overlap 2 1 (by decide) (by decide)).1 using 1; norm_num [Nat.choose]
example (v : Fin 4 → Ket Qubit) :
    ‖Braket.dot (dicke 4 2 (by decide)) (productKet v)‖ ^ 2 ≤ 3 / 8 := by
  have h := (maximum_overlap 4 2 (by decide) (by decide)).1.2 (Set.mem_range_self v)
  convert h using 1; norm_num [Nat.choose]

-- Both extreme weights are product states for every nonempty register.
example (n : ℕ) (hn : 0 < n) : IsGreatest (values n 0 (Nat.zero_le n)) 1 := by
  simpa [values, (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')] using
    (maximum_overlap n 0 hn (Nat.zero_le n)).1
example (n : ℕ) (hn : 0 < n) : IsGreatest (values n n le_rfl) 1 := by
  simpa [values, (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')] using
    (maximum_overlap n n hn le_rfl).1

-- The upper bound for four sites is reached by a product with identical amplitudes.
example : ∃ u : Ket Qubit, u.vec 0 = (Real.sqrt (1 / 2) : ℂ) ∧
    u.vec 1 = (Real.sqrt (1 / 2) : ℂ) ∧
    ‖Braket.dot (dicke 4 2 (by decide)) (productKet (fun _ : Fin 4 ↦ u))‖ ^ 2 = 3 / 8 := by
  convert (maximum_overlap 4 2 (by decide) (by decide)).2 using 1; norm_num [Nat.choose]

end PhyslibExtTest.QuantumInfo.DickeProductOverlap
