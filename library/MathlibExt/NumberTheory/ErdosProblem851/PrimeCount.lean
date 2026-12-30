/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem851.Moments
import MathlibExt.NumberTheory.ErdosProblem851.Volume
import MathlibExt.NumberTheory.ErdosProblem851.Scales
import MathlibExt.NumberTheory.PrimeCounting.ChebyshevThetaLowerBound
import Mathlib.Tactic

/-! # First-moment lower bound for shifts of primes -/

namespace MathlibExt.NumberTheory.Romanoff

open Finset Brun Filter

private theorem many_primes {N R J : ℕ} (hN : 6 ≤ N) (hhi : N < cutoff J ^ (2 * R)) :
    (N : ℝ) ≤ 18 * R * (2 : ℝ) ^ J * ((Nat.primesLE (N / 2)).card : ℝ) := by
  let m := N / 2
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hθ := (MetaMathlibExt.chebyshev_theta_gt_one_third (m : ℝ) hm').le.trans
    (Chebyshev.theta_le_pi_mul_log m)
  have hl : Real.log (m : ℝ) ≤ (2 * R) * (2 : ℝ) ^ J := by
    have hle : m ≤ cutoff J ^ (2 * R) := (Nat.div_le_self ..).trans hhi.le
    have hh := Real.log_le_log (by linarith : 0 < (m : ℝ)) (Nat.cast_le.mpr hle : (m : ℝ) ≤ _)
    simp only [cutoff, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul] at hh
    calc
      _ ≤ (2 * (R : ℝ)) * ((2 : ℝ) ^ J * Real.log 2) := by simpa using hh
      _ ≤ _ := by
        have hlog : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
        nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * (R : ℝ) * 2 ^ J)]
  have hmul := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) m.primeCounting)
  have hrel : N ≤ 3 * m := by dsimp [m]; omega
  rw [Nat.primesLE_card_eq_primeCounting]
  change (N : ℝ) ≤ 18 * R * (2 : ℝ) ^ J * m.primeCounting
  linarith [show (N : ℝ) ≤ 3 * m by exact_mod_cast hrel]

private def goodPrimes (N J : ℕ) : Finset ℕ := (Nat.primesLE (N / 2)).filter (cutoff J < ·)

private theorem missing_primes (N J : ℕ) :
    (Nat.primesLE (N / 2)).card ≤ (goodPrimes N J).card + cutoff J := by
  have hsub : (Nat.primesLE (N / 2)).filter (fun p ↦ ¬ cutoff J < p) ⊆ Ioc 0 (cutoff J) :=
    fun p h ↦ mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp h).1).pos,
      le_of_not_gt (mem_filter.mp h).2⟩
  have h := card_filter_add_card_filter_not (s := Nat.primesLE (N / 2)) (p := (cutoff J < ·))
  change _ ≤ ((Nat.primesLE (N / 2)).filter (cutoff J < ·)).card + _
  have hh := card_le_card hsub
  simp only [Nat.card_Ioc, Nat.sub_zero] at hh
  omega

private def shifts (N J L i : ℕ) : Finset ℕ :=
  if i < L then (goodPrimes N J).image (2 ^ i + ·) else ∅

private theorem shifts_sub_sift {N J L : ℕ} (hL : 2 ^ L + N / 2 < N) (i : ℕ) :
    shifts N J L i ⊆ sift N 2 J (2 ^ i) := by
  unfold shifts
  split_ifs with hi
  · intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    obtain ⟨hp', hpz⟩ := mem_filter.mp hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp'
    refine mem_filter.mpr ⟨mem_range.mpr
      ((Nat.add_le_add (Nat.pow_le_pow_right (by decide) hi.le) hle).trans_lt hL), ?_⟩
    intro q hq hmod
    obtain ⟨hq', _⟩ := mem_filter.mp hq
    obtain ⟨hqZ, hqpr⟩ := Nat.mem_primesLE.mp hq'
    have hd := (Nat.modEq_iff_dvd' (Nat.le_add_right (2 ^ i) p)).mp hmod.symm
    rw [Nat.add_sub_cancel_left] at hd
    rcases (Nat.dvd_prime hpr).mp hd with h1 | h2
    · exact hqpr.ne_one h1
    · omega
  · exact empty_subset _

private theorem shifts_mass (N J L : ℕ) :
    (∑ i ∈ range L, ((shifts N J L i).card : ℝ)) = L * (goodPrimes N J).card := by
  rw [sum_congr rfl (g := fun _ ↦ ((goodPrimes N J).card : ℝ)) (fun i hi ↦ by
    rw [shifts, ite_eq_left (mem_range.mp hi), card_image_of_injective _
      (show Function.Injective (fun x : ℕ ↦ 2 ^ i + x) from fun _ _ h ↦ Nat.add_left_cancel h)])]
  simp

private theorem shifts_give_representations {N J L : ℕ} (hL : 2 ^ L + N / 2 < N) :
    open Classical in
    ((range L).biUnion (shifts N J L)).card ≤ ((range N).filter fun m ↦
      ∃ k p : ℕ, m = 2 ^ k + p ∧ p.Prime).card := by
  classical
  apply card_le_card
  intro m hm
  obtain ⟨i, hi, hmi⟩ := mem_biUnion.mp hm
  have hr := (mem_filter.mp (shifts_sub_sift hL i hmi)).1
  simp only [shifts, mem_range.mp hi, ite_true, mem_image] at hmi
  obtain ⟨p, hp, he⟩ := hmi
  exact mem_filter.mpr ⟨hr, i, p, he.symm, Nat.prime_of_mem_primesLE (mem_filter.mp hp).1⟩

/-- **Finite Romanoff lower bound.** Some absolute $c>0$ satisfies: for every sufficiently large
$N$, at least $cN$ integers $0\le m<N$ can be written $2^k+p$ with $k\ge0$ and $p$ prime. -/
public theorem eventually_prime_count : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    open Classical in
    (N : ℝ) * c ≤ (((range N).filter fun m ↦ ∃ k p : ℕ, m = 2 ^ k + p ∧ p.Prime).card : ℝ) := by
  classical
  obtain ⟨b, hb⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).eventually
    (eventually_ge_atTop (Real.exp 288))).exists
  let d := Real.exp 288 / 2 ^ b
  have hd : d ≤ 1 := (div_le_one (by positivity)).mpr hb
  let u := Real.exp d
  let M := 2 / Real.log 2
  have hM : 0 < M := div_pos (by norm_num) (Real.log_pos (by norm_num))
  let T := max 1 (1 + ∑' k : ℕ, weight (k + (2 + 1)))
  have hT : 0 ≤ T := zero_le_one.trans (le_max_left ..)
  have hrow (j : ℕ) : (∑ i ∈ range j, correction 2 (2 ^ (i + 1) - 1)) ≤ j * T :=
    (sum_correction_le 2 j).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg _))
  let C := u * (M + M ^ 2 * T) + 1
  have hC : 0 < C := by dsimp only [C,u]; positivity
  let R := scalePower b 1
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by simp [R, scalePower])
  let η := 1 / (100 * (R : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η ≤ 1 / 100 := by dsimp [η]; gcongr; linarith
  have hid : η * (100 * (R : ℝ)) = 1 := by dsimp [η]; field_simp
  refine ⟨η ^ 2 / C, by positivity, ?_⟩
  filter_upwards [eventually_scales b 1 hη, eventually_ge_atTop 6] with N hsc hN
  obtain ⟨J, hhi, _, herr, hshift, hcost⟩ := hsc
  simp only [one_mul] at herr hshift hcost
  let L := 2 ^ J
  let E := (cutoff J : ℝ) ^ (8 * (b + 2))
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr : (2 : ℝ) ^ L < N / 2 := by
    have hrate := mul_le_mul_of_nonneg_right hη' hN'.le
    change (2 : ℝ) ^ L ≤ η * N at hshift
    linarith
  have hl : 2 ^ L + N / 2 < N := by
    have hcut : 2 * 2 ^ L < N := by exact_mod_cast (show (2 : ℝ) * 2 ^ L < N by linarith)
    omega
  let S := shifts N J L
  let W := ∑ i ∈ range L, ((S i).card : ℝ)
  have hfirst : N * η ≤ W := by
    have h := many_primes hN hhi
    change (N : ℝ) ≤ 18 * R * (2 : ℝ) ^ J * ((Nat.primesLE (N / 2)).card : ℝ) at h
    have hmiss := (Nat.cast_le (α := ℝ)).mpr (missing_primes N J)
    push_cast at hmiss
    have hm := mul_le_mul_of_nonneg_left hmiss (by positivity : 0 ≤ (2 : ℝ) ^ J)
    have hsc' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ η)
    have hid' : 18 * (R : ℝ) * η = 18 / 100 := by linarith [hid]
    have hf : (N : ℝ) * η ≤ 18 / 100 * ((2 : ℝ) ^ J * ((Nat.primesLE (N / 2)).card : ℝ)) := by
      rw [← hid']; linarith only [hsc']
    change W ≥ _
    dsimp only [W, S]; rw [shifts_mass]; dsimp [L]; push_cast
    push_cast at hcost
    nlinarith [mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ J)
      (Nat.cast_nonneg (α := ℝ) (goodPrimes N J).card)]
  have hsecond := sum_sift_inter_le N J b 2 L S T hT (by decide) hd (shifts_sub_sift hl) hrow
  let v := volume 2 J
  have hv := (volume_pos 2 J).le
  have hμ : (L : ℝ) * v ≤ M := by
    simpa only [L, Nat.cast_pow, Nat.cast_ofNat] using scaled_volume_two_le J
  have hμ' := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg L) hv) hμ 2
  have hq : (∑ i ∈ range L, ∑ j ∈ range L, ((S i ∩ S j).card : ℝ)) ≤ N * C := by
    have hh₁ := mul_le_mul_of_nonneg_left hμ (mul_nonneg hN'.le (Real.exp_pos d).le)
    have hh₂ := mul_le_mul_of_nonneg_left hμ'
      (mul_nonneg (mul_nonneg hN'.le (Real.exp_pos d).le) hT)
    have hηN := mul_le_mul_of_nonneg_right (hη'.trans (by norm_num : (1/100 : ℝ) ≤ 1)) hN'.le
    change _ ≤ L * (N * u * v + E) + (L : ℝ) ^ 2 * (N * u * v ^ 2 * T + E) at hsecond
    change ((L : ℝ) + (L : ℝ) ^ 2) * E ≤ η * N at herr
    dsimp only [C,u] at *
    linarith only [hsecond, hh₁, hh₂, herr, hηN]
  let P := ((range N).filter fun m ↦ ∃ k p : ℕ, m = 2 ^ k + p ∧ p.Prime).card
  have hu : (((range L).biUnion S).card : ℝ) ≤ P := Nat.cast_le.mpr (shifts_give_representations hl)
  have hcs := card_biUnion_moment (range L) S
  have hsq : (N * η) ^ 2 ≤ (P : ℝ) * (N * C) :=
    (pow_le_pow_left₀ (mul_nonneg hN'.le hη.le) hfirst 2).trans (hcs.trans
      (mul_le_mul hu hq (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ by positivity)
        (Nat.cast_nonneg P)))
  change N * (η ^ 2 / C) ≤ (P : ℝ)
  rw [← mul_div_assoc, div_le_iff₀ hC]
  apply (mul_le_mul_iff_left₀ hN').mp
  linarith only [hsq]

end MathlibExt.NumberTheory.Romanoff
