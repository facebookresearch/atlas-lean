/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Counting large roots of integer polynomials

For every `r > 0` there is `C > 0` such that every nonzero `P : ℤ[X]` has at most
`C * (log ‖P‖∞ + 1)` complex roots (with multiplicity) of absolute value greater than `1 + r / 2`,
where `‖P‖∞` is the largest absolute value of a coefficient. The proof compares the product of
`max 1 |ρ⁻¹ z|` over the roots with the sup norm of the rescaled polynomial, as distinct from
the sup norm of the original coefficients.

## Main results

* `Polynomial.card_roots_filter_lt_norm_le_log_supNorm`
-/

@[expose] public section

open Polynomial

namespace Polynomial

/-- For `r > 0` there is `C > 0` with
`#{z ∈ roots P : 1 + r / 2 < ‖z‖} ≤ C * (log ‖P‖∞ + 1)` for all nonzero `P : ℤ[X]`. -/
theorem card_roots_filter_lt_norm_le_log_supNorm :
    ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ P : ℤ[X], P ≠ 0 →
      ((((P.map (Int.castRingHom ℂ)).roots.filter fun z => 1 + r / 2 < ‖z‖).card : ℕ) : ℝ) ≤
        C * (Real.log (P.map (Int.castRingHom ℂ)).supNorm + 1) := by
  intro r hr
  let ρ := Real.sqrt (1 + r / 2)
  have hbase : 1 < 1 + r / 2 := by linarith
  have hρ : 1 < ρ := by
    change 1 < Real.sqrt (1 + r / 2)
    simpa using Real.sqrt_lt_sqrt zero_le_one hbase
  have hρsq : ρ ^ 2 = 1 + r / 2 := by
    change Real.sqrt (1 + r / 2) ^ 2 = 1 + r / 2
    rw [Real.sq_sqrt]
    linarith
  have hratio1 : 1 < ρ / (ρ - 1) := by
    rw [one_lt_div₀ (sub_pos.mpr hρ)]
    linarith
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  refine ⟨(Real.log (ρ / (ρ - 1)) + 1) / Real.log ρ, ?_, ?_⟩
  · exact div_pos (by have := Real.log_pos hratio1; linarith) hlogρ
  intro P hP
  let p : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hp : p ≠ 0 := by
    change P.map (Int.castRingHom ℂ) ≠ 0
    rw [Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int]
    exact hP
  have hρ0 : 0 < ρ := lt_trans zero_lt_one hρ
  have hlead : 1 ≤ ‖p.leadingCoeff‖ := by
    change 1 ≤ ‖(P.map (Int.castRingHom ℂ)).leadingCoeff‖
    rw [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int, eq_intCast]
    norm_cast
    exact Int.one_le_abs (leadingCoeff_ne_zero.mpr hP)
  have hheight : 1 ≤ p.supNorm := by
    calc
      1 ≤ ‖p.leadingCoeff‖ := hlead
      _ = ‖p.coeff p.natDegree‖ := rfl
      _ ≤ p.supNorm := p.le_supNorm p.natDegree
  let s := p.roots.filter fun z => ρ ^ 2 < ‖z‖
  let q := p.scaleRoots ((ρ⁻¹ : ℝ) : ℂ)
  have hfactor (z : ℂ) (hz : z ∈ s) :
      ρ ≤ max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖ := by
    apply le_max_of_le_right
    rw [norm_mul]
    rw [show ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ0)]]
    calc
      ρ = ρ⁻¹ * ρ ^ 2 := by field_simp
      _ ≤ ρ⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_left (Multiset.mem_filter.mp hz).2.le
        (inv_nonneg.mpr hρ0.le)
  have hlarge : ρ ^ s.card ≤
      (p.roots.map fun z => max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖).prod := by
    have hsmall (u : Multiset ℂ)
        (hu : ∀ z ∈ u, ρ ^ 2 < ‖z‖) : ρ ^ u.card ≤
        (u.map fun z => max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖).prod := by
      induction u using Multiset.induction_on with
      | empty => simp
      | @cons z t ih =>
          rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons]
          calc
            ρ ^ t.card * ρ ≤
                (t.map fun z => max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖).prod *
                  max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖ := by
              apply mul_le_mul (ih (fun w hw => hu w (Multiset.mem_cons_of_mem hw)))
              · apply le_max_of_le_right
                rw [norm_mul]
                rw [show ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ by
                  rw [Complex.norm_real, Real.norm_eq_abs,
                    abs_of_pos (inv_pos.mpr hρ0)]]
                calc
                  ρ = ρ⁻¹ * ρ ^ 2 := by field_simp
                  _ ≤ ρ⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_left
                    (hu z (Multiset.mem_cons_self z t)).le (inv_nonneg.mpr hρ0.le)
              · positivity
              · apply Multiset.prod_nonneg
                intro x hx
                obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
                positivity
            _ = max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖ *
                (t.map fun z => max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖).prod := mul_comm _ _
    calc
      ρ ^ s.card ≤ (s.map fun z => max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖).prod :=
        hsmall s fun z hz => (Multiset.mem_filter.mp hz).2
      _ ≤ (p.roots.map fun z => max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖).prod := by
        have hsub : (s.map fun z => max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖) ≤
            (p.roots.map fun z => max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖) :=
          Multiset.map_le_map (Multiset.filter_le _ _)
        obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hsub
        rw [ht, Multiset.prod_add]
        nth_rw 1 [← mul_one
          (s.map fun z => max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖).prod]
        apply mul_le_mul_of_nonneg_left
        · apply Multiset.one_le_prod
          intro x hx
          have hxt : x ∈ (p.roots.map fun z => max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖) := by
            rw [ht]
            exact Multiset.mem_add.mpr (Or.inr hx)
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hxt
          exact le_max_left _ _
        · apply Multiset.prod_nonneg
          intro x hx
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
          positivity
  have hqroots : q.roots = p.roots.map (((ρ⁻¹ : ℝ) : ℂ) * ·) := by
    change (p.scaleRoots (((ρ⁻¹ : ℝ) : ℂ))).roots = _
    rw [roots_scaleRoots]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast inv_ne_zero hρ0.ne')
  have hprod :
      (p.roots.map fun z => max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖).prod ≤ q.mahlerMeasure := by
    have hmapeq : p.roots.map (fun z => max 1 ‖((ρ⁻¹ : ℝ) : ℂ) * z‖) =
        q.roots.map (fun z => max 1 ‖z‖) := by
      rw [hqroots, Multiset.map_map]
      rfl
    rw [hmapeq]
    apply q.prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff
    simpa [q] using hlead
  have hqsum : q.sum (fun _ a => ‖a‖) ≤ p.supNorm * (ρ / (ρ - 1)) := by
    change (p.scaleRoots (((ρ⁻¹ : ℝ) : ℂ))).sum (fun _ a => ‖a‖) ≤ _
    rw [Polynomial.sum]
    calc
      ∑ i ∈ (p.scaleRoots (((ρ⁻¹ : ℝ) : ℂ))).support,
          ‖(p.scaleRoots (((ρ⁻¹ : ℝ) : ℂ))).coeff i‖ ≤
          ∑ i ∈ Finset.range (p.natDegree + 1), p.supNorm * ρ⁻¹ ^ (p.natDegree - i) := by
        have hsubset : (p.scaleRoots (((ρ⁻¹ : ℝ) : ℂ))).support ⊆
            Finset.range (p.natDegree + 1) := by
          intro i hi
          rw [Finset.mem_range]
          rw [← natDegree_scaleRoots p (((ρ⁻¹ : ℝ) : ℂ))]
          exact Nat.lt_succ_of_le (le_natDegree_of_mem_supp _ hi)
        calc
          ∑ i ∈ (p.scaleRoots (((ρ⁻¹ : ℝ) : ℂ))).support,
              ‖(p.scaleRoots (((ρ⁻¹ : ℝ) : ℂ))).coeff i‖ ≤
              ∑ i ∈ Finset.range (p.natDegree + 1),
                ‖(p.scaleRoots (((ρ⁻¹ : ℝ) : ℂ))).coeff i‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
              intro i hi _
              positivity)
          _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
              p.supNorm * ρ⁻¹ ^ (p.natDegree - i) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [coeff_scaleRoots, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hρ0)]
            gcongr
            exact p.le_supNorm i
      _ = p.supNorm * ∑ i ∈ Finset.range (p.natDegree + 1), ρ⁻¹ ^ i := by
        rw [Finset.mul_sum]
        simpa only [Nat.add_sub_cancel] using
          Finset.sum_range_reflect (fun i => p.supNorm * ρ⁻¹ ^ i) (p.natDegree + 1)
      _ ≤ p.supNorm * (1 - ρ⁻¹)⁻¹ := by
        apply mul_le_mul_of_nonneg_left
        · exact ((summable_geometric_of_norm_lt_one (by
              rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ0)]
              exact (inv_lt_one₀ hρ0).mpr hρ)).sum_le_tsum
            _ (fun i hi => by positivity)).trans_eq
            (tsum_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) ((inv_lt_one₀ hρ0).mpr hρ))
        · exact p.supNorm_nonneg
      _ = p.supNorm * (ρ / (ρ - 1)) := by
        congr 1
        field_simp
  have hbound : ρ ^ s.card ≤ p.supNorm * (ρ / (ρ - 1)) :=
    hlarge.trans (hprod.trans (q.mahlerMeasure_le_sum_norm_coeff.trans hqsum))
  have hlog := Real.log_le_log (pow_pos hρ0 _) hbound
  rw [Real.log_pow] at hlog
  rw [Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one hheight))
    (ne_of_gt (lt_trans zero_lt_one hratio1))] at hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogρ]
  have hx : 0 ≤ Real.log p.supNorm := Real.log_nonneg hheight
  have hb : 0 ≤ Real.log (ρ / (ρ - 1)) := (Real.log_pos hratio1).le
  have hmul : 0 ≤ Real.log (ρ / (ρ - 1)) * Real.log p.supNorm := mul_nonneg hb hx
  have hfinal : (s.card : ℝ) * Real.log ρ ≤
      (Real.log (ρ / (ρ - 1)) + 1) * (Real.log p.supNorm + 1) := by
    calc
      (s.card : ℝ) * Real.log ρ ≤ Real.log p.supNorm + Real.log (ρ / (ρ - 1)) := hlog
      _ ≤ (Real.log (ρ / (ρ - 1)) + 1) * (Real.log p.supNorm + 1) := by
        nlinarith
  simpa [p, s, ρ, hρsq] using hfinal

end Polynomial
