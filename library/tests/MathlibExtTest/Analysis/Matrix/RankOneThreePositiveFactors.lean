/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.RankOneThreePositiveFactors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three positive factors for rank-one matrices on two coordinates

The off-diagonal matrix unit has explicit positive rank-one factors despite not being
Hermitian. On a single coordinate line, neither a negative sign nor an imaginary phase is
possible; the positive projection itself is possible.
-/

open scoped ComplexOrder

namespace Matrix.RankOneTriple.Examples

private abbrev V := Fin 2 → ℂ
private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private def e : V := ![1, 0]
private def f : V := ![0, 1]
private def w : V := ![1, 1]
private abbrev H (v : V) := vecMulVec v (star v)
private abbrev three (T : M) := ∃ A B C : M, A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧
  A * B * C = T

private lemma nz_e : e ≠ 0 := by intro h; have h0 := congrFun h 0; norm_num [e] at h0
private lemma nz_f : f ≠ 0 := by intro h; have h1 := congrFun h 1; norm_num [f] at h1

private lemma rank_square (v : V) (hv : v ≠ 0) : (H v).rank = 1 := by
  have ne : H v ≠ 0 := vecMulVec_ne_zero hv (star_ne_zero.mpr hv)
  have ub : (H v).rank ≤ 1 := rank_vecMulVec_le v (star v)
  by_contra h; have z : (H v).rank = 0 := by omega
  have bot : (H v).mulVecLin.range = ⊥ := Submodule.finrank_eq_zero.mp (by
    simpa only [Matrix.finrank_range_mulVecLin] using z)
  apply ne; apply Matrix.toLin'.injective; rw [map_zero]; exact LinearMap.range_eq_bot.mp bot

example : (H e).PosSemidef ∧ (H w).PosSemidef ∧ (H f).PosSemidef ∧
    (H e).rank = 1 ∧ (H w).rank = 1 ∧ (H f).rank = 1 ∧
    H e * H w * H f = vecMulVec e (star f) := by
  have nw : w ≠ 0 := by intro h; have h0 := congrFun h 0; norm_num [w] at h0
  refine ⟨posSemidef_vecMulVec_self_star _, posSemidef_vecMulVec_self_star _,
    posSemidef_vecMulVec_self_star _, rank_square _ nz_e, rank_square _ nw, rank_square _ nz_f, ?_⟩
  have l : star e ⬝ᵥ w = 1 := by norm_num [e, w, dotProduct, Fin.sum_univ_two]
  have r : star w ⬝ᵥ f = 1 := by norm_num [w, f, dotProduct, Fin.sum_univ_two]
  change vecMulVec e (star e) * vecMulVec w (star w) * vecMulVec f (star f) = _
  rw [vecMulVec_mul_vecMulVec, l, one_smul, vecMulVec_mul_vecMulVec, r, one_smul]

example : three (vecMulVec e (star f)) := by
  apply (three_factors_iff e f nz_e nz_f).1.mpr; left
  apply linearIndependent_fin2.mpr; refine ⟨nz_f, ?_⟩
  intro z hz; have h0 := congrFun hz 0
  change z * f 0 = e 0 at h0; norm_num [e, f] at h0

private lemma dependent (z : ℂ) : ¬LinearIndependent ℂ ![z • e, e] := by
  intro h; exact (linearIndependent_fin2.mp h).2 z rfl

private lemma scalar_exclusion (z : ℂ) (hz : z ≠ 0) (bad : ¬(0 : ℂ) ≤ z) :
    ¬three (vecMulVec (z • e) (star e)) := by
  intro h
  rcases (three_factors_iff (z • e) e (smul_ne_zero hz nz_e) nz_e).1.mp h with li | ps
  · exact dependent z li
  · apply bad; simpa [e, vecMulVec_apply, Pi.smul_apply, smul_eq_mul] using ps.diag_nonneg (i := 0)

example : ¬three (vecMulVec ((-1 : ℂ) • e) (star e)) :=
  scalar_exclusion _ (by norm_num) (by norm_num [Complex.le_def])

example : ¬three (vecMulVec (Complex.I • e) (star e)) :=
  scalar_exclusion _ Complex.I_ne_zero (by norm_num [Complex.le_def])

example : ∃ A B C : M, A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧
    A.rank = 1 ∧ B.rank = 1 ∧ C.rank = 1 ∧ A * B * C = H e :=
  (three_factors_iff e e nz_e nz_e).2.mpr (Or.inr (posSemidef_vecMulVec_self_star _))

end Matrix.RankOneTriple.Examples
