/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.AbsoluteTrace
public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.ClassicalUpperBound
public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025LowerBound
public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.SchurLowerBound

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree

/-!
# Smith's strict upper bound for the Schur–Siegel–Smyth trace constant

`MathlibExt.NumberTheory.SchurSiegelSmyth.smith2024UpperBound_wanted` follows from a pencil of
polynomials of degree eighteen. Iterated preimages under the map `t ↦ t² - 2` give polynomials
with disjoint sets of positive real roots and mean root `17 / 9`.

The bound is Theorem 1.1 of A. Smith, *Algebraic integers with conjugates in a prescribed
distribution*, Annals of Mathematics 200 (1), 2024 (not read; unverified).
The pencil uses the degree-eighteen data credited to Table 2 of J.-M. Sac-Épée,
*Small degree Salem numbers with trace −3* (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SchurSiegelSmyth

open Polynomial

private def num {R : Type*} [CommRing R] (x : R) : R :=
  1 - 60 * x + 1272 * x ^ 2 - 13583 * x ^ 3 + 84657 * x ^ 4 -
    336026 * x ^ 5 + 900295 * x ^ 6 - 1695115 * x ^ 7 + 2307207 * x ^ 8 -
    2314651 * x ^ 9 + 1732740 * x ^ 10 - 973598 * x ^ 11 + 410364 * x ^ 12 -
    128723 * x ^ 13 + 29529 * x ^ 14 - 4799 * x ^ 15 + 522 * x ^ 16 - 34 * x ^ 17 + x ^ 18

private def den {R : Type*} [CommRing R] (x : R) : R :=
  6 * x - 177 * x ^ 2 + 2115 * x ^ 3 - 13634 * x ^ 4 + 54110 * x ^ 5 -
    142556 * x ^ 6 + 261298 * x ^ 7 - 343497 * x ^ 8 + 330140 * x ^ 9 -
    234458 * x ^ 10 + 123386 * x ^ 11 - 47865 * x ^ 12 + 13480 * x ^ 13 -
    2675 * x ^ 14 + 354 * x ^ 15 - 28 * x ^ 16 + x ^ 17

private theorem num_eval₂ {R : Type*} [CommRing R] (x : R) :
    (num (X : ℤ[X])).eval₂ (Int.castRingHom R) x = num x := by
  simp [num, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat]

private theorem den_eval₂ {R : Type*} [CommRing R] (x : R) :
    (den (X : ℤ[X])).eval₂ (Int.castRingHom R) x = den x := by
  simp [den, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat]

private theorem num_properties :
    (num (X : ℤ[X])).Monic ∧ (num (X : ℤ[X])).natDegree = 18 ∧
      (num (X : ℤ[X])).nextCoeff = -34 := by
  have hd : (num (X : ℤ[X])).natDegree = 18 := by
    unfold num
    compute_degree!
  refine ⟨?_, hd, ?_⟩
  · unfold num
    monicity!
  · rw [nextCoeff_of_natDegree_pos (by omega), hd]
    norm_num [num, coeff_add, coeff_sub, coeff_one, coeff_ofNat_mul, coeff_X, coeff_X_pow]

private theorem den_properties :
    (den (X : ℤ[X])).Monic ∧ (den (X : ℤ[X])).natDegree = 17 := by
  unfold den
  exact ⟨by monicity!, by compute_degree!⟩

private def sample (i : Fin 19) : ℚ :=
  (![0, 73, 121, 186, 382, 531, 637, 1014, 1394, 1582, 1929, 2225, 2367, 2900,
    3197, 3611, 3885, 4186, 9000] : Fin 19 → ℚ) i / 1000

private theorem sample_strictMono : StrictMono sample := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [sample, Matrix.cons_val]

private theorem sample_nonneg (i : Fin 19) : 0 ≤ sample i :=
  le_trans (by norm_num [sample] : 0 ≤ sample 0)
    (sample_strictMono.monotone (Fin.zero_le i))

set_option maxRecDepth 16000 in
private theorem sign_certificate : ∀ i : Fin 19,
    2 * |den (sample i)| < (-1 : ℚ) ^ i.val * num (sample i) := by
  intro i
  fin_cases i <;> norm_num [num, den, sample, Matrix.cons_val]

private theorem pencil_sign {t : ℝ} (ht : |t| ≤ 2) (i : Fin 19) :
    0 < (-1 : ℝ) ^ i.val * (num (sample i : ℝ) - t * den (sample i : ℝ)) := by
  have hs := sign_certificate i
  have hq : 2 * |den (sample i : ℝ)| < (-1 : ℝ) ^ i.val * num (sample i : ℝ) := by
    unfold num den at hs ⊢
    exact_mod_cast hs
  have hu : |(-1 : ℝ) ^ i.val * (t * den (sample i : ℝ))| ≤
      2 * |den (sample i : ℝ)| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  rw [mul_sub]
  exact sub_pos.mpr ((le_abs_self _).trans_lt (hu.trans_lt hq))

private theorem root_in_gap {t : ℝ} (ht : |t| ≤ 2) (j : Fin 18) :
    ∃ x ∈ Set.Ioo (sample j.castSucc : ℝ) (sample j.succ : ℝ), num x - t * den x = 0 := by
  let g (x : ℝ) := (-1 : ℝ) ^ j.val * (num x - t * den x)
  have h₁ : 0 < g (sample j.castSucc) := pencil_sign ht j.castSucc
  have h₂ : g (sample j.succ) < 0 := by
    have hs := pencil_sign ht j.succ
    change 0 < (-1 : ℝ) ^ (j.val + 1) * _ at hs
    rw [pow_succ, mul_neg_one, neg_mul] at hs
    exact neg_pos.mp hs
  have hlt : (sample j.castSucc : ℝ) < sample j.succ := by
    exact_mod_cast sample_strictMono (show j.castSucc < j.succ by exact Nat.lt_succ_self _)
  have hg : Continuous g := by
    unfold g num den
    fun_prop
  obtain ⟨x, hx, hx₀⟩ := intermediate_value_Icc' hlt.le hg.continuousOn ⟨h₂.le, h₁.le⟩
  refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩, ?_⟩
  · intro e
    exact h₁.ne' (e ▸ hx₀)
  · intro e
    exact h₂.ne (e ▸ hx₀)
  · exact (mul_eq_zero.mp hx₀).resolve_left (pow_ne_zero _ (by norm_num))

private theorem positive_of_pencil_zero {t : ℝ} (ht : |t| ≤ 2) {z : ℂ}
    (hz : num z - (t : ℂ) * den z = 0) : z.im = 0 ∧ 0 < z.re := by
  let p : ℂ[X] := (num (X : ℤ[X])).map (Int.castRingHom ℂ) -
    C (t : ℂ) * (den (X : ℤ[X])).map (Int.castRingHom ℂ)
  have hpdeg : p.natDegree = 18 := by
    have hnum := (num_properties.1.natDegree_map (Int.castRingHom ℂ)).trans num_properties.2.1
    have hden := (den_properties.1.natDegree_map (Int.castRingHom ℂ)).trans den_properties.2
    unfold p
    rw [natDegree_sub_eq_left_of_natDegree_lt, hnum]
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)
  have hpne : p ≠ 0 := by
    intro h
    simp [h] at hpdeg
  have ev (w : ℂ) : p.eval w = num w - (t : ℂ) * den w := by
    simp [p, ← eval₂_eq_eval_map, num_eval₂, den_eval₂]
  choose x hx hx₀ using root_in_gap ht
  let y (j : Fin 18) : ℂ := x j
  have hxmono : StrictMono x := by
    intro i j hij
    apply (hx i).2.trans_le
    apply le_trans _ (hx j).1.le
    exact_mod_cast sample_strictMono.monotone (show i.succ ≤ j.castSucc from hij)
  have hy : Function.Injective y := Complex.ofReal_injective.comp hxmono.injective
  classical
  let s := Finset.univ.image y
  have hs : s ⊆ p.roots.toFinset := by
    intro w hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
    rw [Multiset.mem_toFinset, mem_roots hpne, IsRoot, ev]
    change num (x j : ℂ) - (t : ℂ) * den (x j : ℂ) = 0
    have hj := hx₀ j
    unfold num den at hj ⊢
    exact_mod_cast hj
  have heq : s = p.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le hs ?_
    have hcard : s.card = 18 := by simp [s, Finset.card_image_of_injective _ hy]
    rw [hcard, ← hpdeg]
    exact p.roots.toFinset_card_le.trans (card_roots' p)
  have hz' : z ∈ s := by
    rw [heq, Multiset.mem_toFinset, mem_roots hpne, IsRoot, ev]
    exact hz
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz'
  exact ⟨Complex.ofReal_im _, (by exact_mod_cast sample_nonneg j.castSucc :
    (0 : ℝ) ≤ sample j.castSucc).trans_lt (hx j).1⟩

set_option maxHeartbeats 2000000 in
-- The Bézout identity requires normalizing products of polynomials of degree up to eighteen.
private theorem num_den_disjoint (z : ℂ) (hp : num z = 0) : den z ≠ 0 := by
  intro hq
  have h :
      num z * (1 + 1962 * z + 164529 * z ^ 2 - 3208903 * z ^ 3 + 22757984 * z ^ 4 -
        86491769 * z ^ 5 + 203590847 * z ^ 6 - 320070063 * z ^ 7 + 351111693 * z ^ 8 -
        275633754 * z ^ 9 + 156744005 * z ^ 10 - 64627386 * z ^ 11 + 19107873 * z ^ 12 -
        3943774 * z ^ 13 + 538926 * z ^ 14 - 43770 * z ^ 15 + 1598 * z ^ 16) +
      den z * (-317 - 17365 * z + 1365902 * z ^ 2 - 20639702 * z ^ 3 + 140170050 * z ^ 4 -
        536287429 * z ^ 5 + 1294391438 * z ^ 6 - 2107529878 * z ^ 7 + 2414757405 * z ^ 8 -
        1999329218 * z ^ 9 + 1214414140 * z ^ 10 - 544190467 * z ^ 11 + 179240442 * z ^ 12 -
        42768919 * z ^ 13 + 7177330 * z ^ 14 - 801546 * z ^ 15 + 53358 * z ^ 16 -
        1598 * z ^ 17) = 1 := by
    unfold num den
    ring
  simp [hp, hq] at h

private noncomputable def pullback : ℕ → ℤ[X]
  | 0 => num X
  | n + 1 => pullback n ^ 2 - C 2 * (den X) ^ (2 ^ (n + 1))

private theorem pullback_properties (n : ℕ) :
    (pullback n).Monic ∧ (pullback n).natDegree = 18 * 2 ^ n ∧
      (pullback n).nextCoeff = -34 * (2 : ℤ) ^ n := by
  induction n with
  | zero => simpa [pullback] using num_properties
  | succ n ih =>
    obtain ⟨hm, hd, hc⟩ := ih
    let a := pullback n ^ 2
    let b := C (2 : ℤ) * den X ^ (2 ^ (n + 1))
    have ha : a.natDegree = 18 * 2 ^ (n + 1) := by
      dsimp [a]
      rw [natDegree_pow, hd, pow_succ]
      ring
    have hb : b.natDegree ≤ 17 * 2 ^ (n + 1) := by
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow, den_properties.2, mul_comm])
    have hpow : 0 < (2 : ℕ) ^ (n + 1) := by positivity
    have hlt : b.natDegree < a.natDegree - 1 := by omega
    have hlt' : b.natDegree < a.natDegree := by omega
    have hd' : (a - b).natDegree = a.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt hlt'
    change (a - b).Monic ∧ _ ∧ _
    refine ⟨(hm.pow 2).sub_of_left (degree_lt_degree hlt'), hd'.trans ha, ?_⟩
    change (a - b).nextCoeff = _
    rw [nextCoeff_of_natDegree_pos (by omega), hd', coeff_sub, coeff_eq_zero_of_natDegree_lt hlt,
      sub_zero, ← nextCoeff_of_natDegree_pos (by omega)]
    change (pullback n ^ 2).nextCoeff = _
    rw [hm.nextCoeff_pow, hc, pow_succ]
    ring

private def step (z : ℂ) : ℂ := z ^ 2 - 2

private theorem pullback_eval (n : ℕ) (z : ℂ) (h : den z ≠ 0) :
    (pullback n).eval₂ (Int.castRingHom ℂ) z =
      (den z) ^ (2 ^ n) * (step^[n]) (num z / den z) := by
  induction n with
  | zero =>
    simp only [pullback, num_eval₂, pow_zero, pow_one, Function.iterate_zero_apply]
    field_simp [h]
  | succ n ih =>
    have htwo : (C (2 : ℤ)).eval₂ (Int.castRingHom ℂ) z = 2 := by
      rw [eval₂_C]
      norm_num
    simp only [pullback, eval₂_sub, eval₂_mul, eval₂_pow, htwo, den_eval₂, ih,
      Function.iterate_succ_apply', step, pow_succ (2 : ℕ) n, pow_mul]
    ring

private theorem pullback_eval_at_pole (n : ℕ) (z : ℂ) (h : den z = 0) :
    (pullback n).eval₂ (Int.castRingHom ℂ) z = (num z) ^ (2 ^ n) := by
  induction n with
  | zero => simp [pullback, num_eval₂]
  | succ n ih =>
    rw [pullback, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_pow, den_eval₂, h, ih,
      zero_pow (by positivity : 2 ^ (n + 1) ≠ 0), mul_zero, sub_zero, pow_succ (2 : ℕ) n, pow_mul]

private theorem preimage_real {z : ℂ} (hi : (step z).im = 0) (hr : |(step z).re| ≤ 2) :
    z.im = 0 ∧ |z.re| ≤ 2 := by
  have him : z.re * z.im = 0 := by
    simp [step, pow_two, Complex.mul_im] at hi
    linear_combination hi / 2
  have hre : (step z).re = z.re ^ 2 - z.im ^ 2 - 2 := by
    simp [step, pow_two, Complex.mul_re]
  have hz : z.im = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · have hlo := (abs_le.mp hr).1
      rw [hre, h] at hlo
      nlinarith
    · exact h
  have hsq : z.re ^ 2 ≤ 2 ^ 2 := by
    have hhi := (abs_le.mp hr).2
    rw [hre, hz] at hhi
    nlinarith
  exact ⟨hz, (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by simpa [sq_abs] using hsq)⟩

private theorem preimage_zero_real (n : ℕ) {z : ℂ} (h : (step^[n]) z = 0) :
    z.im = 0 ∧ |z.re| ≤ 2 := by
  induction n generalizing z with
  | zero =>
    change z = 0 at h
    subst z
    norm_num
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨hi, hr⟩ := ih h
    exact preimage_real hi hr

private theorem parameter_of_root {n : ℕ} {z : ℂ}
    (hz : (pullback n).eval₂ (Int.castRingHom ℂ) z = 0) :
    den z ≠ 0 ∧ (step^[n]) (num z / den z) = 0 := by
  have hn : den z ≠ 0 := by
    intro hpole
    rw [pullback_eval_at_pole n z hpole] at hz
    exact (pow_ne_zero _ (fun e => num_den_disjoint z e hpole)) hz
  rw [pullback_eval n z hn] at hz
  exact ⟨hn, (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hn)⟩

private theorem positive_pullback {n : ℕ} {z : ℂ}
    (hz : (pullback n).eval₂ (Int.castRingHom ℂ) z = 0) : z.im = 0 ∧ 0 < z.re := by
  obtain ⟨hne, hstep⟩ := parameter_of_root hz
  let w := num z / den z
  obtain ⟨hi, hr⟩ := preimage_zero_real n hstep
  have hw : (w.re : ℂ) = w := by
    apply Complex.ext
    · simp
    · simpa using hi.symm
  apply positive_of_pencil_zero hr
  rw [hw, sub_eq_zero]
  exact (div_mul_cancel₀ _ hne).symm

private theorem zero_not_periodic {n : ℕ} (h : 0 < n) : (step^[n]) (0 : ℂ) ≠ 0 := by
  have hfixed (k : ℕ) : (step^[k]) (2 : ℂ) = 2 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; norm_num [step]
  obtain _ | n := n
  · omega
  rw [Function.iterate_succ_apply, show step 0 = -2 by norm_num [step]]
  obtain _ | n := n
  · norm_num
  rw [Function.iterate_succ_apply, show step (-2) = 2 by norm_num [step], hfixed]
  norm_num

private theorem pullback_index {m n : ℕ} {z : ℂ}
    (hm : (pullback m).eval₂ (Int.castRingHom ℂ) z = 0)
    (hn : (pullback n).eval₂ (Int.castRingHom ℂ) z = 0) : m = n := by
  have distinct {i j : ℕ} (hij : i < j)
      (hi : (step^[i]) (num z / den z) = 0)
      (hj : (step^[j]) (num z / den z) = 0) : False := by
    have heq : j - i + i = j := Nat.sub_add_cancel hij.le
    rw [← heq, Function.iterate_add_apply, hi] at hj
    exact zero_not_periodic (by omega) hj
  rcases lt_trichotomy m n with h | h | h
  · exact (distinct h (parameter_of_root hm).2 (parameter_of_root hn).2).elim
  · exact h
  · exact (distinct h (parameter_of_root hn).2 (parameter_of_root hm).2).elim

private theorem minpoly_int_trace {z : ℂ} (hz : IsIntegral ℤ z) :
    conjugates z = ((minpoly ℤ z).map (Int.castRingHom ℂ)).roots ∧
      degree z = (minpoly ℤ z).natDegree ∧
      absoluteTrace z = -((minpoly ℤ z).nextCoeff : ℝ) / (minpoly ℤ z).natDegree := by
  let f := minpoly ℤ z
  let fc := f.map (Int.castRingHom ℂ)
  have hf : f.Monic := minpoly.monic hz
  have hmap : (minpoly ℚ z).map (algebraMap ℚ ℂ) = fc := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz, Polynomial.map_map]
    rfl
  have hroots : conjugates z = fc.roots := by rw [conjugates, aroots, hmap]
  have hd : degree z = f.natDegree := by
    rw [degree, ← (minpoly.monic (hz.tower_top : IsIntegral ℚ z)).natDegree_map
      (algebraMap ℚ ℂ), hmap, hf.natDegree_map]
  have hsum : fc.roots.sum = -fc.nextCoeff := by
    rw [(IsAlgClosed.splits fc).nextCoeff_eq_neg_sum_roots_of_monic (hf.map _), neg_neg]
  refine ⟨hroots, hd, ?_⟩
  rw [absoluteTrace, trace, hroots, hd, hsum]
  have hcast : fc.nextCoeff = (f.nextCoeff : ℂ) := by
    apply nextCoeff_map_eq_of_isUnit_leadingCoeff
    rw [hf.leadingCoeff]
    exact isUnit_one
  rw [hcast, Complex.neg_re, Complex.intCast_re]

private theorem coefficient_bound (b : ℝ) (p : ℤ[X]) (hm : p.Monic)
    (hlarge : ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → b ≤ absoluteTrace z) :
    b * p.natDegree ≤ -(p.nextCoeff : ℝ) := by
  by_cases hd : p.natDegree = 0
  · simp [nextCoeff, hd]
  let pc := p.map (Int.castRingHom ℂ)
  have hdeg : pc.natDegree ≠ 0 := by simpa [pc, hm.natDegree_map] using hd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root pc
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)).ne'
  have hev : p.eval₂ (Int.castRingHom ℂ) z = 0 := by
    rw [eval₂_eq_eval_map]
    exact hz
  have hint : IsIntegral ℤ z := ⟨p, hm, hev⟩
  let f := minpoly ℤ z
  have hf : f.Monic := minpoly.monic hint
  obtain ⟨g, hpg⟩ : f ∣ p := minpoly.isIntegrallyClosed_dvd hint hev
  have hg : g.Monic := hf.of_mul_monic_left (hpg ▸ hm)
  obtain ⟨_, hdf, htr⟩ := minpoly_int_trace hint
  have hdfpos : 0 < f.natDegree := hdf ▸ degree_pos_of_isIntegral_int hint
  have h₁ : b * f.natDegree ≤ -(f.nextCoeff : ℝ) := by
    have hz' := hlarge z hev
    rw [htr] at hz'
    exact (le_div_iff₀ (by exact_mod_cast hdfpos)).mp hz'
  have h₂ := coefficient_bound b g hg (fun w hw => hlarge w (by simp [hpg, eval₂_mul, hw]))
  rw [hpg, hf.natDegree_mul hg, hf.nextCoeff_mul hg]
  push_cast
  linarith only [h₁, h₂]
termination_by p.natDegree
decreasing_by
  rw [hpg, hf.natDegree_mul hg]
  omega

private theorem positive_of_integer_root {p : ℤ[X]} (hm : p.Monic) {z : ℂ}
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0)
    (hpos : ∀ w : ℂ, p.eval₂ (Int.castRingHom ℂ) w = 0 → w.im = 0 ∧ 0 < w.re) :
    IsTotallyPositive z := by
  have hint : IsIntegral ℤ z := ⟨p, hm, hz⟩
  refine ⟨hint, fun w hw => hpos w ?_⟩
  obtain ⟨hroots, -, -⟩ := minpoly_int_trace hint
  rw [hroots, mem_roots ((minpoly.monic hint).map _).ne_zero, IsRoot, ← eval₂_eq_eval_map] at hw
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint (p := p) hz
  simp [hg, eval₂_mul, hw]

private theorem witness_for_pullback (n : ℕ) :
    ∃ z : ℂ, (pullback n).eval₂ (Int.castRingHom ℂ) z = 0 ∧
      absoluteTrace z < (189 / 100 : ℝ) := by
  by_contra! h
  obtain ⟨hm, hd, ht⟩ := pullback_properties n
  have hh := coefficient_bound (189 / 100) (pullback n) hm h
  rw [hd, ht] at hh
  push_cast at hh
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  linarith only [hh, hp]

/-- **Smith's upper bound for the Schur–Siegel–Smyth trace constant.** The
Schur–Siegel–Smyth trace constant $C_{86}$, an extended real number, satisfies
$C_{86} < 1.89831$.

Source: Smith (2024), strict upper bound `C₈₆ < 1.89831` (the form of
Smith's theorem recorded in the neighbouring
`AlgebraicIntegersWanted` file as `lambda_SSS < 1.89831`), disproving
the conjectured value `2`: infinitely many totally positive algebraic
integers have absolute trace below `1.89831`. -/
public theorem smith2024UpperBound_wanted :
    schurSiegelSmythConstant < ((189831 / 100000 : ℝ) : EReal) := by
  have hub : schurSiegelSmythConstant ≤ ((189 / 100 : ℝ) : EReal) := by
    apply schurSiegelSmythConstant_le_iff.mpr
    intro b hb
    apply EReal.coe_le_coe_iff.mpr
    by_contra! h
    choose z hz htrace using witness_for_pullback
    have hinj : Function.Injective z := by
      intro i j hij
      exact pullback_index (hij ▸ hz i) (hz j)
    refine (Set.infinite_range_of_injective hinj).not_finite (hb.2.subset ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨positive_of_integer_root (pullback_properties n).1 (hz n)
      (fun _ => positive_pullback), (htrace n).trans h⟩
  exact hub.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))

end MathlibExt.NumberTheory.SchurSiegelSmyth
