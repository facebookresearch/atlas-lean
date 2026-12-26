/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Matrix Protocol

private lemma chooseCols {K X Y : Type*} [Field K] [Finite X] [Fintype Y] (M : Matrix X Y K) :
    ∃ c : Fin M.rank → Y, (M.submatrix id c).rank = M.rank := by
  classical
  let := Fintype.ofFinite X
  have ex := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  rw [M.finrank_span_range_col] at ex
  obtain ⟨b,hb,span,_⟩ := ex
  choose c hc using hb
  refine ⟨c, ?_⟩
  rw [← (M.submatrix id c).finrank_span_range_col,
    show (M.submatrix id c).col = b from funext hc, span, M.finrank_span_range_col]

private lemma minor {K X Y : Type*} [Field K] [Finite X] [Fintype Y] (M : Matrix X Y K) :
    ∃ (r : Fin M.rank → X) (c : Fin M.rank → Y), (M.submatrix r c).det ≠ 0 := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨c,hc⟩ := chooseCols M
  let B := M.submatrix id c
  have rb : B.rank = M.rank := hc
  have ex := Submodule.exists_fun_fin_finrank_span_eq K (Set.range B.row)
  rw [← B.rank_eq_finrank_span_row,rb] at ex
  obtain ⟨b,hb,_,li⟩ := ex
  choose r hr using hb
  refine ⟨r,c,?_⟩
  have rows : (M.submatrix r c).row = b := funext hr
  rw [← rows] at li
  have unit := mulVec_surjective_iff_isUnit.mp li.mulVec_surjective
  exact ((isUnit_iff_isUnit_det _).mp unit).ne_zero

private lemma transfer {X Y : Type*} [Finite X] [Fintype Y] (Z : Matrix X Y ℤ)
    (K L : Type) [Field K] [Field L] (h : ∀ a : ℤ, (a : K) ≠ 0 → (a : L) ≠ 0) :
    (Z.map (Int.castRingHom K)).rank ≤ (Z.map (Int.castRingHom L)).rank := by
  classical
  obtain ⟨r,c,ne⟩ := minor (Z.map (Int.castRingHom K))
  let D := (Z.submatrix r c).det
  have castDet (F : Type) [Field F] : (D : F) = ((Z.map (Int.castRingHom F)).submatrix r c).det :=
    (Int.castRingHom F).map_det _
  have hd : (D : K) ≠ 0 := by rwa [castDet]
  have detL : ((Z.map (Int.castRingHom L)).submatrix r c).det ≠ 0 := (castDet L) ▸ h D hd
  have full := rank_of_det_ne_zero detL
  simpa only [Fintype.card_fin] using
    full.ge.trans ((Z.map (Int.castRingHom L)).rank_submatrix_le r c)

private lemma castBool {X Y : Type*} (f : X → Y → Bool) (F : Type) [Field F] :
    (commMatrix ℤ f).map (Int.castRingHom F) = commMatrix F f := by
  ext x y; cases h : f x y <;> simp [commMatrix,Matrix.map_apply,h]

private lemma up {X Y : Type*} [Finite X] [Fintype Y] (f : X → Y → Bool)
    (K L : Type) [Field K] [Field L] [CharZero L] :
    (commMatrix K f).rank ≤ (commMatrix L f).rank := by
  simpa only [castBool] using transfer (commMatrix ℤ f) K L
    (fun a h => Int.cast_ne_zero.mpr (fun eq => h (by simp [eq])))

/-- **Changing the field of a communication matrix.** Give a finite Boolean matrix the entries
zero and one in each of three fields. The rational and real ranks coincide; the rank over the
field of two elements cannot exceed their common value.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644) (not read; unverified).
The statement and proof here are this formalization’s own. -/
theorem communication_rank_fields {X Y : Type*} [Finite X] [Fintype Y] (f : X → Y → Bool) :
    (commMatrix ℚ f).rank = (commMatrix ℝ f).rank ∧
      (commMatrix (ZMod 2) f).rank ≤ (commMatrix ℝ f).rank := by
  exact ⟨le_antisymm (up f ℚ ℝ) (up f ℝ ℚ),up f (ZMod 2) ℝ⟩

end MathlibExt.Computability.CommunicationComplexity
