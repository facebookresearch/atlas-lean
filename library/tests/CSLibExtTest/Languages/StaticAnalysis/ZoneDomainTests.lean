/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.ZoneDomain
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the zone domain

One integer variable $x = v_1$ with the zone $0 \le x \le 2$: the bound $2$ on $v_1 - v_0$, the
bound $0$ on $v_0 - v_1$ and a zero diagonal. The matrix is its own closure. Forgetting $x$
removes both bounds, the translation $x := x + 3$ gives $3 \le x \le 5$, the copy $x := 4$ gives
the bounds $4$ and $-4$, the guard $x \le 1$ tightens the upper bound, and the guard $x \le -1$
gives $\bot$. The copy with $\ell = k$ writes its constant on the diagonal: $\bot$ for $-1$, and
for $2$ the matrix with $x$ forgotten. The entry-by-entry closure of the $2 \times 2$ matrix
returns the closure and takes $2^3 + 2 = 10$ units of time.
-/

namespace CSLibExtTest.Languages.StaticAnalysis.ZoneDomainTests

open Cslib.StaticAnalysis

-- The zone `0 ≤ x ≤ 2` of one integer variable.
private def box : Matrix (Fin 2) (Fin 2) (WithTop ℤ) :=
  !![0, 2; 0, 0]

/-- The zone of `box` is the interval `0 ≤ x ≤ 2`. -/
example (s : Fin 1 → ℤ) : s ∈ zoneDomain box ↔ 0 ≤ s 0 ∧ s 0 ≤ 2 := by
  have v0 : zoneValuation s 0 = 0 := rfl
  have v1 : zoneValuation s 1 = s 0 := rfl
  have b01 : box 0 1 = ((2 : ℤ) : WithTop ℤ) := rfl
  have b10 : box 1 0 = ((0 : ℤ) : WithTop ℤ) := rfl
  simp only [zoneDomain, Set.mem_ofPred_eq, mem_dbmDomain]
  constructor
  · intro h
    have h01 := h 0 1
    have h10 := h 1 0
    rw [v0, v1, b01] at h01
    rw [v0, v1, b10] at h10
    have a := WithTop.coe_le_coe.mp h01
    have b := WithTop.coe_le_coe.mp h10
    omega
  · rintro ⟨h0, h2⟩ i j
    fin_cases i <;> fin_cases j
    · exact WithTop.coe_le_coe.mpr (show (0 : ℤ) - 0 ≤ 0 by omega)
    · exact WithTop.coe_le_coe.mpr (show s 0 - 0 ≤ (2 : ℤ) by omega)
    · exact WithTop.coe_le_coe.mpr (show (0 : ℤ) - s 0 ≤ 0 by omega)
    · exact WithTop.coe_le_coe.mpr (show s 0 - s 0 ≤ (0 : ℤ) by omega)

/-- `box` is its own closure. -/
example : zoneClosure box = ↑box := by
  decide

/-- Forgetting `x` removes both bounds. -/
example : zoneForget 0 box = !![0, ⊤; ⊤, 0] := by
  decide

/-- The translation `x := x + 3` gives the bounds `5` and `-3`. -/
example : zoneTranslate 0 3 box = !![0, 5; -3, 0] := by
  decide

/-- The copy `x := v₀ + 4`, that is `x := 4`, gives the bounds `4` and `-4`. -/
example : zoneCopyOffset 0 0 4 box = ↑(!![0, 4; -4, 0] : Matrix (Fin 2) (Fin 2) (WithTop ℤ)) := by
  decide

/-- The guard `x - v₀ ≤ 1`, that is `x ≤ 1`, tightens the upper bound. -/
example : zoneGuard 0 1 1 box = ↑(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (WithTop ℤ)) := by
  decide

/-- The guard `x ≤ -1` contradicts `0 ≤ x`, and gives `⊥`. -/
example : zoneGuard 0 1 (-1) box = ⊥ := by
  decide

/-- The copy `x := x + (-1)`, written with `ℓ = k`, puts `-1` on the diagonal, which gives `⊥`. -/
example : zoneCopyOffset 0 1 (-1) box = ⊥ := by
  decide

/-- The copy with `ℓ = k` and the constant `2` puts `2` on the diagonal, and the closure resets it
to `0`: the result is `box` with `x` forgotten. -/
example : zoneCopyOffset 0 1 2 box = ↑(!![0, ⊤; ⊤, 0] : Matrix (Fin 2) (Fin 2) (WithTop ℤ)) := by
  decide

/-- The entry-by-entry closure of `box` returns its closure, `box` itself. -/
example : (zoneClosureTimed box).ret = ↑box := by
  rw [(zoneClosureTimed_ret_time box).1]
  decide

/-- The entry-by-entry closure of the `2 × 2` matrix `box` takes `2 ^ 3 + 2 = 10` units of time. -/
example : (zoneClosureTimed box).time = 10 := by
  rw [(zoneClosureTimed_ret_time box).2]
  norm_num

/-- The zone of `⊥` is empty. -/
example : zoneDomainBot (⊥ : WithBot (Matrix (Fin 2) (Fin 2) (WithTop ℤ))) = ∅ := rfl

end CSLibExtTest.Languages.StaticAnalysis.ZoneDomainTests
