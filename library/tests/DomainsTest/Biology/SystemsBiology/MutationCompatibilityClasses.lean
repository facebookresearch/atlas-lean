/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.MutationCompatibilityClasses

/-! # Loss- and gain-of-function mutations on the network `E + S ⇌ C`

The network has the elemental species `E = .inl 0` and `S = .inl 1`, the compound `C = .inr 0`
containing one `E` and one `S`, the binding reaction `0 : E + S → C` and the dissociation reaction
`1 : C → E + S`.
-/

namespace DomainsTest.Biology.SystemsBiology.MutationCompatibilityClasses

open Domains.Biology.SystemsBiology.MutationCompatibilityClasses Matrix

-- The stoichiometric matrix of `E + S ⇌ C`: the binding column is `(-1, -1, 1)` and the
-- dissociation column is its negative.
private noncomputable def esc : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ :=
  Matrix.of fun i r ↦ (if r = 0 then 1 else -1) * Sum.elim (fun _ ↦ -1) (fun _ ↦ 1) i

-- The compound `C` contains one `E` and one `S`.
private def escN₂ : Matrix (Fin 2) (Fin 1) ℕ := fun _ _ ↦ 1

-- The network is weakly elemented: the rows `(1, 0, 1)` and `(0, 1, 1)` of `[I, N₂]` form a basis
-- of `ker Sᵀ`.
example : IsWeaklyElemented esc escN₂ := by
  refine isWeaklyElemented_iff.mpr
    (isConservationBasis_iff.mpr ⟨linearIndependent_row_elementedMatrix escN₂, ?_⟩)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext r
    fin_cases k <;> fin_cases r <;>
      simp [esc, escN₂, elementedMatrix_def, Matrix.mulVec, dotProduct, Matrix.row,
        Matrix.fromCols, Matrix.one_apply]
  · intro γ hγ
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hγ
    have h0 := congrFun hγ 0
    simp [esc, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun k ↦ γ (.inl k), ?_⟩
    funext i
    rcases i with i | i <;> fin_cases i <;>
      simp [escN₂, elementedMatrix_def, Matrix.row, Matrix.fromCols, Fin.sum_univ_two,
        Matrix.one_apply]
    linarith

-- The loss of function of `E` sends `(E, S, C) = (2, 3, 1)`, with conserved totals `(3, 4)`, to
-- `(0, 4, 0)`, with conserved totals `(0, 4)`.
example : lossOfFunction escN₂ 0 (Sum.elim ![2, 3] ![1]) = Sum.elim ![0, 4] ![0] ∧
    elementedMatrix escN₂ *ᵥ Sum.elim ![2, 3] ![1] = ![3, 4] ∧
    elementedMatrix escN₂ *ᵥ lossOfFunction escN₂ 0 (Sum.elim ![2, 3] ![1]) = ![0, 4] := by
  have hc : elementedMatrix escN₂ *ᵥ Sum.elim ![2, 3] ![1] = ![3, 4] := by
    funext k
    fin_cases k <;>
      simp [escN₂, elementedMatrix_def, Matrix.mulVec, dotProduct] <;> norm_num
  have hP : lossOfFunction escN₂ 0 (Sum.elim ![2, 3] ![1]) = Sum.elim ![0, 4] ![0] := by
    funext i
    rcases i with i | i <;> fin_cases i <;>
      simp [lossOfFunction_apply, hc, escN₂, Matrix.mulVec, dotProduct]
  refine ⟨hP, hc, ?_⟩
  rw [mulVec_lossOfFunction, hc]
  funext k
  fin_cases k <;> simp

-- The gain of function that removes the dissociation reaction `1` zeroes its column, keeps the rank
-- of the stoichiometric matrix and so keeps every compatibility class.
example : gainOfFunction {1} esc = (Matrix.of fun i r ↦ if r = 0 then esc i 0 else 0) ∧
    (gainOfFunction {1} esc).rank = esc.rank ∧
    ∀ x, compatibilityClass (gainOfFunction {1} esc) x = compatibilityClass esc x := by
  have hG : gainOfFunction {1} esc = (Matrix.of fun i r ↦ if r = 0 then esc i 0 else 0) := by
    ext i r
    fin_cases r <;> simp [gainOfFunction_apply]
  have hrange : LinearMap.range (gainOfFunction {1} esc).mulVecLin =
      LinearMap.range esc.mulVecLin := by
    refine le_antisymm (range_gainOfFunction_le _ _) ?_
    rintro _ ⟨w, rfl⟩
    refine ⟨![w 0 - w 1, 0], ?_⟩
    funext i
    rcases i with i | i <;> fin_cases i <;>
      simp [gainOfFunction_apply, esc, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hrank : (gainOfFunction {1} esc).rank = esc.rank := by
    rw [← Matrix.finrank_range_mulVecLin, hrange, Matrix.finrank_range_mulVecLin]
  exact ⟨hG, hrank, compatibilityClass_gainOfFunction hrank⟩

end DomainsTest.Biology.SystemsBiology.MutationCompatibilityClasses
