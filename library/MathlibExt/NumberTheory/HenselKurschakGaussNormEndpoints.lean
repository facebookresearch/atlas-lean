/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Hensel–Kürschák's endpoint formula for the Gauss norm

## References

* P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
  Theorem 1.78, p. 55.
-/

namespace MetaMathlibExt
open Polynomial
private lemma bound {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {f : K[X]} (hm : f.Monic) (hf : Irreducible f) (i : ℕ) :
    ‖f.coeff i‖ ≤ max ‖f.coeff 0‖ 1 := by
  by_cases ht : ∃ x : K, 1 < ‖x‖
  · let : NontriviallyNormedField K := ⟨ht⟩
    by_cases hi : i < f.natDegree
    · let : Fact (Irreducible f) := ⟨hf⟩
      let L := AdjoinRoot f
      let : Module.Finite K L := hm.finite_adjoinRoot
      have h := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow K L (AdjoinRoot.root f)
      rw [spectralNorm,AdjoinRoot.minpoly_root hm.ne_zero,hm.leadingCoeff,inv_one,C_1,mul_one] at h
      have H := le_ciSup (spectralValueTerms_bddAbove f) i
      change spectralValueTerms f i ≤ spectralValue f at H
      rw [spectralValueTerms_of_lt_natDegree f hi,h] at H
      let n : ℝ := f.natDegree; let d := n-i
      have dn : 0<d := sub_pos.mpr (by dsimp [n]; exact_mod_cast hi)
      have hn : 0<n := by dsimp [n]; exact_mod_cast (by omega : 0<f.natDegree)
      change ‖f.coeff i‖^(1/d) ≤ ‖f.coeff 0‖^(1/n) at H
      have B := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) H dn.le
      rw [← Real.rpow_mul (norm_nonneg _),← Real.rpow_mul (norm_nonneg _),
        show 1/d*d=1 by field_simp,Real.rpow_one] at B
      have de : 0 ≤ 1/n*d := by positivity
      have le : 1/n*d≤1 := by rw [one_div,inv_mul_le_iff₀ hn]; dsimp [d]; linarith
      apply B.trans; rcases le_total ‖f.coeff 0‖ 1 with hc|hc
      · exact (Real.rpow_le_one (norm_nonneg _) hc de).trans (le_max_right ..)
      · exact (Real.rpow_one _ ▸ Real.rpow_le_rpow_of_exponent_le hc le).trans (le_max_left ..)
    · rcases (Nat.le_of_not_gt hi).eq_or_lt with he|he
      · rw [← he,coeff_natDegree,hm.leadingCoeff,norm_one]; exact le_max_right ..
      · rw [coeff_eq_zero_of_natDegree_lt he,norm_zero]
        exact (norm_nonneg _).trans (le_max_left ..)
  · exact (le_of_not_gt (fun h ↦ ht ⟨_,h⟩)).trans (le_max_right ..)

/-- **The endpoint coefficients determine the Gauss norm of an irreducible polynomial.**
Let $K$ be a complete non-Archimedean normed field and $f$ an irreducible polynomial over $K$
with nonzero constant and leading coefficients. Its Gauss norm at radius one, the maximum
norm of its coefficients, is the larger of the constant and leading coefficient norms.
The hypothesis that the constant coefficient is nonzero is kept because the source assumes it;
Clark states the nonzero constant-term hypothesis; omitting it is derived here.

Source: P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
Theorem 1.78 (Hensel–Kürschák), p. 55, states the endpoint formula. -/
public theorem hensel_kurschak_gauss_norm_endpoints {K : Type*} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] (f : K[X]) (hf : Irreducible f)
    (hl : f.leadingCoeff ≠ 0) :
    f.gaussNorm (NormedField.toAbsoluteValue K) 1 = max ‖f.coeff 0‖ ‖f.leadingCoeff‖ := by
  have low (i : ℕ) := f.le_gaussNorm (NormedField.toAbsoluteValue K) (zero_le_one : (0:ℝ)≤1) i
  change ∀ i, ‖f.coeff i‖ * (1:ℝ)^i ≤ _ at low
  simp only [one_pow,mul_one] at low
  apply le_antisymm _ (max_le (low 0) (by simpa only [coeff_natDegree] using low f.natDegree))
  obtain ⟨i,hi⟩ := f.exists_eq_gaussNorm (NormedField.toAbsoluteValue K) 1
  rw [hi,one_pow,mul_one]
  change ‖f.coeff i‖ ≤ _
  have h := bound (monic_mul_leadingCoeff_inv hf.ne_zero)
    (irreducible_mul_leadingCoeff_inv.mpr hf) i
  simp only [coeff_mul_C,norm_mul,norm_inv] at h
  have hpos : 0<‖f.leadingCoeff‖ := norm_pos_iff.mpr hl
  have hh := mul_le_mul_of_nonneg_right h hpos.le
  rwa [max_mul_of_nonneg _ _ hpos.le,mul_assoc,inv_mul_cancel₀ hpos.ne',mul_one,mul_assoc,
    inv_mul_cancel₀ hpos.ne',mul_one,one_mul] at hh

end MetaMathlibExt
