/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CircularArcColoring

namespace MetaMathlibExt.Complexity.NPComplete.CircularArcColoring

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private def repeated (k : ℕ) : List Bool :=
  bitEncode ((1, [(0, 0), (0, 0)], k) : CircularArcColoringInstance)

-- The two copies of a singleton arc are distinct vertices. They require two colors,
-- and the well-formedness bound rules out every larger palette.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool), IsPolyTime v ∧
    ∀ k, (∃ w : List Bool, w.length ≤ p.eval (repeated k).length ∧ v (repeated k, w)) ↔ k = 2 := by
  obtain ⟨p, v, ht, hv⟩ := circularArcColoring_mem_NP
  refine ⟨p, v, ht, fun k => ?_⟩
  rw [← hv]
  simp only [repeated, circularArcColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨-, -, hle⟩, f, hf⟩
    change k ≤ 2 at hle
    have hne := hf (0 : Fin 2) (1 : Fin 2) (by decide : (0 : Fin 2) ≠ 1)
      ⟨0, Nat.zero_lt_one, by simp [OnArc], by simp [OnArc]⟩
    change Fin 2 → Fin k at f
    have hd : (f 0).val ≠ (f 1).val := fun e => hne (Fin.ext e)
    omega
  · rintro rfl
    exact ⟨by unfold WellFormed; decide, id, fun _ _ h _ => h⟩

end MetaMathlibExt.Complexity.NPComplete.CircularArcColoring
