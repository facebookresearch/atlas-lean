/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PisotNumber
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A lower bound for Pisot numbers

We compare a minimal polynomial and its reciprocal with a polynomial of the same modulus
on the unit circle but without zeros on the closed disk. The maximum principle then detects
the first coefficient at which the two integer polynomials differ.
-/

namespace MetaMathlibExt

open Polynomial Metric
open scoped ComplexConjugate

private lemma disk_bound (p d : ℂ[X]) (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → d.eval z ≠ 0)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ ‖d.eval z‖) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p.eval z‖ ≤ ‖d.eval z‖ := by
  have h : DifferentiableOn ℂ (fun w => p.eval w / d.eval w) (closedBall (0 : ℂ) 1) :=
    p.differentiableOn.div d.differentiableOn fun w hw => hd w (by simpa using hw)
  rw [← div_le_one (norm_pos_iff.mpr (hd z hz)), ← norm_div]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (h.diffContOnCl_ball le_rfl) _ (by simpa [closure_ball (0 : ℂ) one_ne_zero] using hz)
  intro w hw
  have hw' : ‖w‖ = 1 := by simpa using frontier_ball_subset_sphere hw
  simpa only [norm_div, div_le_one (norm_pos_iff.mpr (hd w hw'.le))] using hb w hw'

private lemma integer_disk_bound (p : ℤ[X]) (d : ℂ[X]) (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → d.eval z ≠ 0)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → 3 * ‖aeval z p‖ ≤ ‖d.eval z‖) (hp : p ≠ 0) :
    3 ≤ ‖d.eval 0‖ := by
  obtain ⟨f, hf⟩ : X ^ p.natTrailingDegree ∣ p :=
    X_pow_dvd_iff.mpr fun _ => coeff_eq_zero_of_lt_natTrailingDegree
  have hf0 : f.coeff 0 ≠ 0 := by
    have hn : p.coeff p.natTrailingDegree ≠ 0 := trailingCoeff_ne_zero.mpr hp
    have he : p.coeff p.natTrailingDegree = f.coeff 0 := by
      calc
        _ = (X ^ p.natTrailingDegree * f).coeff p.natTrailingDegree :=
          congrArg (fun g : ℤ[X] => g.coeff p.natTrailingDegree) hf
        _ = _ := by simpa using coeff_X_pow_mul f p.natTrailingDegree 0
    rwa [he] at hn
  have h := disk_bound (C 3 * f.map (algebraMap ℤ ℂ)) d hd (by
    intro z hz
    specialize hb z hz
    rw [hf, map_mul, map_pow, aeval_X, norm_mul, norm_pow, hz, one_pow, one_mul] at hb
    simpa [eval_map, aeval_def, norm_mul] using hb) 0 (by simp)
  simp [eval_map, eval₂_at_zero] at h
  have ho : (1 : ℝ) ≤ |(f.coeff 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hf0
  linarith

private lemma circle_estimate (a b d : ℂ) (ha : ‖a‖ = ‖d‖) (hb : ‖b‖ = ‖d‖) :
    3 * ‖a - b‖ ≤ ‖10 * d - 4 * (a + b)‖ := by
  have h := parallelogram_law_with_norm ℂ a b
  rw [ha, hb] at h
  have ht := norm_sub_norm_le (10 * d) (4 * (a + b))
  rw [norm_mul, norm_mul] at ht
  norm_num at ht
  have hu : ‖a + b‖ ≤ 2 * ‖d‖ := by linarith [norm_add_le a b]
  suffices 3 * ‖a - b‖ ≤ 10 * ‖d‖ - 4 * ‖a + b‖ by linarith
  nlinarith [sq_nonneg (5 * ‖a + b‖ - 8 * ‖d‖), norm_nonneg (a - b), norm_nonneg d]

private lemma reciprocal_of_disk_bound (a b : ℤ[X]) (d : ℂ[X])
    (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → d.eval z ≠ 0)
    (ha : ∀ z : ℂ, ‖z‖ = 1 → ‖aeval z a‖ = ‖d.eval z‖)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖aeval z b‖ = ‖d.eval z‖)
    (ha0 : a.coeff 0 = 1) (hb0 : b.coeff 0 = 1)
    {r : ℝ} (hd0 : d.eval 0 = r) (hr : 1 < r) (hr' : r < 11 / 10) : a = b := by
  let A := a.map (algebraMap ℤ ℂ)
  let B := b.map (algebraMap ℤ ℂ)
  let W := C 10 * d - C 4 * (A + B)
  have hW : ∀ z : ℂ, ‖z‖ ≤ 1 → W.eval z ≠ 0 := by
    intro z hz
    have hA := disk_bound A d hd (fun w hw => by simpa only [A, eval_map_algebraMap] using
      (ha w hw).le) z hz
    have hB := disk_bound B d hd (fun w hw => by simpa only [B, eval_map_algebraMap] using
      (hb w hw).le) z hz
    simp only [W, eval_sub, eval_mul, eval_C, eval_add]
    intro he
    have hn := congrArg norm (sub_eq_zero.mp he)
    rw [norm_mul, norm_mul] at hn
    norm_num at hn
    linarith [norm_add_le (A.eval z) (B.eval z), norm_pos_iff.mpr (hd z hz)]
  by_contra h
  have hle := integer_disk_bound (a - b) W hW (by
    intro z hz
    simpa only [W, A, B, eval_sub, eval_mul, eval_C, eval_add, eval_map_algebraMap, map_sub]
      using circle_estimate _ _ _ (ha z hz) (hb z hz)) (sub_ne_zero.mpr h)
  have h0 : W.eval 0 = ((10 * r - 4 * (1 + 1) : ℝ) : ℂ) := by
    simp [W, A, B, hd0, ha0, hb0, eval_map, eval₂_at_zero]
  rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle
  linarith

private lemma norm_reverse_circle (p : ℤ[X]) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖aeval z p.reverse‖ = ‖aeval z p‖ := by
  have hne : z ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
  let := invertibleOfNonzero (inv_ne_zero hne)
  have h := eval₂_reverse_mul_pow (algebraMap ℤ ℂ) z⁻¹ p
  rw [invOf_eq_inv, inv_inv, Complex.inv_eq_conj hz] at h
  have hc := p.hom_eval₂ (algebraMap ℤ ℂ) (starRingEnd ℂ) z
  rw [RingHom.ext_int ((starRingEnd ℂ).comp (algebraMap ℤ ℂ)) (algebraMap ℤ ℂ)] at hc
  rw [← hc] at h
  simpa only [aeval_def, norm_mul, norm_pow, Complex.norm_conj, hz, one_pow, mul_one]
    using congrArg norm h

-- Replace the one factor of the reciprocal with a zero inside the disk.
private lemma disk_companion {r : ℝ} (hr : 1 < r) (p : ℤ[X]) (hm : p.Monic)
    (hs : (p.map (algebraMap ℤ ℂ)).Separable) (hp : aeval (r : ℂ) p = 0)
    (hroot : ∀ z : ℂ, aeval z p = 0 → z ≠ r → ‖z‖ < 1) :
    ∃ d : ℂ[X], d.eval 0 = r ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → d.eval z ≠ 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖aeval z p.reverse‖ = ‖d.eval z‖ := by
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show (p.map (algebraMap ℤ ℂ)).IsRoot (r : ℂ) from
    by rwa [IsRoot, eval_map_algebraMap])
  have hqm : q.Monic := (monic_X_sub_C (r : ℂ)).of_mul_monic_left (by
    rw [← hq]; exact hm.map _)
  rw [hq] at hs
  have hq' (z : ℂ) (hz : 1 ≤ ‖z‖) : q.eval z ≠ 0 := by
    intro he
    refine hz.not_gt (hroot z ?_ ?_)
    · rw [← eval_map_algebraMap, hq, eval_mul, he, mul_zero]
    · rintro rfl
      exact not_isUnit_X_sub_C _ (hs.isCoprime.isUnit_of_dvd (dvd_iff_isRoot.mpr he))
  refine ⟨(C (r : ℂ) - X) * q.reverse, ?_, ?_, ?_⟩
  · simp [← coeff_zero_eq_eval_zero q.reverse, coeff_zero_reverse, hqm.leadingCoeff]
  · intro z hz
    rw [eval_mul, eval_sub, eval_C, eval_X]
    apply mul_ne_zero (sub_ne_zero.mpr (fun e => by rw [← e, hrn] at hz; linarith))
    by_cases hz0 : z = 0
    · simp [hz0, ← coeff_zero_eq_eval_zero q.reverse, coeff_zero_reverse, hqm.leadingCoeff]
    let := invertibleOfNonzero (inv_ne_zero hz0)
    have he := eval₂_reverse_eq_zero_iff (RingHom.id ℂ) z⁻¹ q
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at he
    exact fun h => hq' _ (by rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hz0)).mpr hz)
      (he.mp h)
  · intro z hz
    have hrz : ‖1 - (r : ℂ) * z‖ = ‖(r : ℂ) - z‖ := by
      calc
        _ = ‖z * conj (z - (r : ℂ))‖ := by
          rw [map_sub, Complex.conj_ofReal, mul_sub, ← Complex.inv_eq_conj hz,
            mul_inv_cancel₀ (norm_ne_zero_iff.mp (by simp [hz])), mul_comm z]
        _ = _ := by rw [norm_mul, hz, one_mul, Complex.norm_conj, norm_sub_rev]
    have hrp : p.reverse.map (algebraMap ℤ ℂ) = (p.map (algebraMap ℤ ℂ)).reverse := by
      rw [reverse, reverse, hm.natDegree_map, reflect_map]
    have hrev : reverse (X - C (r : ℂ)) = 1 - C (r : ℂ) * X := by
      rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one]
    rw [← eval_map_algebraMap, hrp, hq, reverse_mul_of_domain, hrev]
    simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one, norm_mul, hrz]

private lemma not_reciprocal {r : ℝ} (hr : 1 < r) (hr' : r < 11 / 10) (p : ℤ[X])
    (hm : p.Monic) (hp : aeval (r : ℂ) p = 0)
    (hroot : ∀ z : ℂ, aeval z p = 0 → z ≠ r → ‖z‖ < 1)
    (he : p.reverse = C (p.coeff 0) * p) : False := by
  have h1 : aeval (1 : ℂ) p ≠ 0 := fun h => by
    simpa using hroot 1 h (by exact_mod_cast hr.ne)
  have hi : 1 ≤ ‖aeval (1 : ℂ) p‖ := by
    rw [aeval_def, eval₂_at_one] at h1 ⊢
    have hn : p.eval 1 ≠ 0 := by intro h; simp [h] at h1
    rw [algebraMap_int_eq, Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn
  have hdist (z : ℂ) (hz : aeval z p = 0) : ‖1 - z‖ < 1 := by
    by_cases heq : z = r
    · rw [heq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hz0 : z ≠ 0 := by
      rintro rfl
      have hz' : aeval (0 : ℂ) p.reverse = 0 := by rw [he, map_mul, hz, mul_zero]
      simp [aeval_def, eval₂_at_zero, coeff_zero_reverse, hm.leadingCoeff] at hz'
    let := invertibleOfNonzero (inv_ne_zero hz0)
    have h := eval₂_reverse_eq_zero_iff (algebraMap ℤ ℂ) z⁻¹ p
    rw [invOf_eq_inv, inv_inv, ← aeval_def, ← aeval_def, he, map_mul, hz, mul_zero] at h
    have hz' : z⁻¹ = r := by
      by_contra hne
      have hlt := hroot _ (h.mp rfl) hne
      rw [norm_inv] at hlt
      exact (one_lt_inv₀ (norm_pos_iff.mpr hz0) |>.mpr (hroot z hz heq)).not_ge hlt.le
    rw [← inv_inv z, hz', ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have := inv_le_one_of_one_le₀ hr.le
    have := inv_pos.mpr (zero_lt_one.trans hr)
    constructor <;> linarith
  let P := p.map (algebraMap ℤ ℂ)
  have hn : (r : ℂ) ∈ P.roots := (mem_roots (hm.map _).ne_zero).mpr
    (by rwa [IsRoot, eval_map_algebraMap])
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hn
  have hlt : ∀ z ∈ s, ‖1 - z‖ ≤ 1 := by
    intro z hz
    apply (hdist z _).le
    rw [← eval_map_algebraMap]
    exact (mem_roots (hm.map _).ne_zero).mp (by rw [hs]; exact Multiset.mem_cons_of_mem hz)
  have hprod : ‖(s.map (fun z => 1 - z)).prod‖ ≤ 1 := by
    clear hs
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hlt a (by simp))).trans
        (ih fun z hz => hlt z (Multiset.mem_cons_of_mem hz))
  rw [← eval_map_algebraMap, (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic (hm.map _),
    hs, Multiset.map_cons, Multiset.prod_cons, norm_mul] at hi
  exact (hdist _ hp).not_ge (hi.trans (mul_le_of_le_one_right (norm_nonneg _) hprod))

/-- Every Pisot number is at least `11 / 10`. -/
public theorem IsPisotNumber.lower_bound {r : ℝ} (h : IsPisotNumber r) : 11 / 10 ≤ r := by
  obtain ⟨hint, hr, hroots⟩ := h
  by_contra! hr'
  let p := minpoly ℤ r
  have hm : p.Monic := minpoly.monic hint
  have hp : aeval (r : ℂ) p = 0 := by
    rw [show (r : ℂ) = algebraMap ℝ ℂ r by rfl, aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hroot (z : ℂ) (hz : aeval z p = 0) (hne : z ≠ r) : ‖z‖ < 1 :=
    hroots z ((mem_roots (hm.map (algebraMap ℤ ℂ)).ne_zero).mpr
      (by rwa [IsRoot, eval_map_algebraMap])) hne
  have hi : IsIntegral ℚ r := hint.tower_top
  have hq : minpoly ℚ r = p.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℝ hint
  have hs : (p.map (algebraMap ℤ ℂ)).Separable := by
    have hsep := (minpoly.irreducible hi).separable
    rw [hq] at hsep
    rw [IsScalarTower.algebraMap_eq ℤ ℚ ℂ, ← map_map]
    exact hsep.map
  obtain ⟨d, hd0, hd, ha⟩ := disk_companion hr p hm hs hp hroot
  have hb (z : ℂ) (hz : ‖z‖ = 1) : ‖aeval z p‖ = ‖d.eval z‖ :=
    (norm_reverse_circle p z hz).symm.trans (ha z hz)
  have hc : p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by
    have hn := minpoly.coeff_zero_ne_zero hi (zero_lt_one.trans hr).ne'
    rw [hq, coeff_map] at hn
    have hn' : p.coeff 0 ≠ 0 := by intro e; simp [e] at hn
    have hle := disk_bound (p.map (algebraMap ℤ ℂ)) d hd (fun z hz => by
      rw [eval_map_algebraMap, hb z hz]) 0 (by simp)
    rw [hd0, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hle
    simp [eval_map, eval₂_at_zero] at hle
    have hlt : |p.coeff 0| < 2 := by exact_mod_cast (show |(p.coeff 0 : ℝ)| < 2 by linarith)
    rw [abs_lt] at hlt
    omega
  apply not_reciprocal hr hr' p hm hp hroot
  refine reciprocal_of_disk_bound _ _ d hd ha ?_ ?_ ?_ hd0 hr hr'
  · intro z hz
    rcases hc with e | e <;> simp [e, hb z hz]
  · rw [coeff_zero_reverse, hm.leadingCoeff]
  · rcases hc with e | e <;> simp [e]

end MetaMathlibExt
