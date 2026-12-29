/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
public import MathlibExt.NumberTheory.PrimeClusters.ProductProfile
import MathlibExt.NumberTheory.DuffinSchaeffer.Arithmetic
import MathlibExt.NumberTheory.PrimeCounting.MertensSecondTheorem
import Mathlib.Tactic

/-!
# Size of the sieve profile

A single omitted prime changes the sum of reciprocals at each scale by at most one.
The contribution of primes dividing the fixed modulus is retained in both bounds,
so that the gain after conditioning is uniform in the modulus.
-/

namespace MathlibExt.NumberTheory.PrimeClusters

open Finset
open Filter MetaMathlibExt


/-- Primes up to `N` available after pre-sieving modulo `W` and omitting `e`. -/
@[expose] public def sievePrimes (W e N : ℕ) : Finset ℕ :=
  (N.primesLE \ W.primeFactors).erase e

/-- For each `k` there is a threshold `D` such that the sum of `localLoss k p` over any
finite set of natural numbers `p > D` is at most `1/100`. -/
public lemma exists_loss_cutoff (k : ℕ) :
    ∃ D : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, D < p) → ∑ p ∈ P, localLoss k p ≤ 1 / 100 := by
  have h : Summable (localLoss k) := by
    unfold localLoss
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (64 * (k : ℝ) ^ 2)
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h (1 / 100) (by norm_num)
  refine ⟨s.sup id,fun P hp ↦ le_trans (Real.le_norm_self _) (hs P ?_).le⟩
  exact disjoint_left.mpr fun p hP hps ↦ (hp p hP).not_ge (le_sup (f := id) hps)

private noncomputable def density (W : ℕ) : ℝ :=
  Real.exp (-(∑ p ∈ W.primeFactors, 1 / (p : ℝ)))

private lemma density_lower {W : ℕ} (hW : 0 < W) :
    (W.totient : ℝ) / W ≤ density W := by
  rw [DuffinSchaeffer.cast_totient_eq_mul_prod,
    mul_div_cancel_left₀ _ (by positivity : (W:ℝ) ≠ 0), density, ← sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod₀
  · intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [sub_nonneg]
    exact (div_le_one (by linarith)).mpr h.le
  intro p _
  linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]

private lemma reciprocal_erase (P : Finset ℕ) (e : ℕ) :
    (∑ p ∈ P, 1 / (p : ℝ)) - 1 ≤ ∑ p ∈ P.erase e, 1 / (p : ℝ) := by
  by_cases h : e ∈ P
  · have h1 : 1 / (e : ℝ) ≤ 1 := by
      rcases e.eq_zero_or_pos with rfl | he
      · simp
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast he)
    linarith [sum_erase_add P (fun p ↦ 1 / (p : ℝ)) h]
  rw [erase_eq_of_notMem h]
  linarith

private noncomputable def lowerConstant := Real.exp (meisselMertensConstant - 2)

private noncomputable def profileUnit (W Y : ℕ) := lowerConstant * density W * Real.log Y

private lemma reciprocal_bounds (W : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ,
      profileUnit W N ≤ Real.exp (∑ p ∈ sievePrimes W e N, 1 / (p : ℝ)) ∧
      Real.exp (∑ p ∈ sievePrimes W e N, 1 / (p : ℝ)) ≤ 27 * profileUnit W N := by
  have hm := tendsto_sum_primesLE_one_div_sub_log_log
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop W,
    hm.eventually (gt_mem_nhds (show meisselMertensConstant < meisselMertensConstant + 1 by
      linarith)), hm.eventually (lt_mem_nhds
        (show meisselMertensConstant - 1 < meisselMertensConstant by linarith))] with N hn hw hu hl
  intro e
  have hp := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hs : W.primeFactors ⊆ N.primesLE := fun p h ↦ Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_mem_primeFactors h).trans hw, Nat.prime_of_mem_primeFactors h⟩
  have he : profileUnit W N = Real.exp (meisselMertensConstant - 2 +
      -(∑ p ∈ W.primeFactors, 1 / (p : ℝ)) + Real.log (Real.log N)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hp]; rfl
  rw [he]
  unfold sievePrimes
  constructor
  · rw [Real.exp_le_exp]
    refine le_trans ?_ (reciprocal_erase _ _)
    rw [sum_sdiff_eq_sub hs]
    linarith
  · have he3 : Real.exp 3 ≤ 27 := by
      rw [show (3:ℝ) = (↑(3:ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3).trans_eq (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he3 (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)) ?_
    rw [sum_sdiff_eq_sub hs]
    linarith

private lemma scale_bounds (r W : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ e : ℕ, ∀ j : Fin r,
      let F := scaleFactor (sievePrimes W e (Y ^ (2 ^ r))) Y j
      profileUnit W Y * 2 ^ j.val ≤ F ∧ F ≤ 27 * profileUnit W Y * 2 ^ j.val := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (reciprocal_bounds W)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with Y hy hY
  intro e j
  let m := Y ^ (2 ^ j.val)
  have hm : m ≤ Y ^ (2 ^ r) := Nat.pow_le_pow_right hY
    (Nat.pow_le_pow_right (by decide) j.isLt.le)
  have hf : (sievePrimes W e (Y ^ (2 ^ r))).filter (· ≤ m) = sievePrimes W e m := by
    ext p
    unfold sievePrimes
    rw [mem_filter, mem_erase, mem_erase, Finset.mem_sdiff, Finset.mem_sdiff,
      Nat.mem_primesLE, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨he,⟨⟨_,hp⟩,hw⟩⟩,hl⟩ ↦ ⟨he,⟨hl,hp⟩,hw⟩,
      fun ⟨he,⟨hl,hp⟩,hw⟩ ↦ ⟨⟨he,⟨hl.trans hm,hp⟩,hw⟩,hl⟩⟩
  have he : profileUnit W m = profileUnit W Y * 2 ^ j.val := by
    unfold profileUnit m
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have h := hN m (hy.trans (Nat.le_self_pow (by positivity) _)) e
  rw [he, ← mul_assoc] at h
  unfold m at hf
  simp only [scaleFactor, hf]
  exact h

private lemma unit_large (W : ℕ) : ∀ᶠ Y : ℕ in atTop, 1 ≤ profileUnit W Y := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (hl.const_mul_atTop (show 0 < lowerConstant * density W by
    unfold lowerConstant density; positivity)).eventually_ge_atTop 1

/-- Product cutoff when there are `2^r` slots and `r` choices of scale at each slot. -/
@[expose] public def sieveRadius (r Y : ℕ) : ℕ := Y ^ (8192 * 2 ^ r * r)

/-- Every scale used by the profile is at most the product cutoff for positive `r,Y`. -/
public lemma le_sieveRadius {r Y : ℕ} (hr : 0 < r) (hy : 0 < Y) :
    Y ^ (2 ^ r) ≤ sieveRadius r Y := by
  unfold sieveRadius
  apply Nat.pow_le_pow_right hy
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 8192)).trans (Nat.le_mul_of_pos_right _ hr)

private lemma budget {r Y : ℕ} (hr : 0 < r) {S : Finset (Fin (2 ^ r))} (hs : S.card ≤ 1) :
    64 * Real.log Y * (∑ i, if i ∈ S then (2:ℝ) * 2 ^ r else 108 * r) ≤
      Real.log (sieveRadius r Y) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (S.card : ℝ) ≤ 1 := by exact_mod_cast hs
  have hsum : (∑ i, if i ∈ S then (2:ℝ) * 2 ^ r else 108 * r) ≤
      2 * 2 ^ r + (2:ℝ) ^ r * (108 * r) := by
    calc
      _ ≤ ∑ i : Fin (2 ^ r), ((if i ∈ S then (2:ℝ) * 2 ^ r else 0) + 108 * r) := by
        apply sum_le_sum
        intro i _
        split <;> simp
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact add_le_add_left (mul_le_of_le_one_left (by positivity) hs') _
  refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num)
    (Real.log_natCast_nonneg Y))).trans ?_
  rw [sieveRadius, Nat.cast_pow, Real.log_pow]
  push_cast
  have h := mul_le_mul_of_nonneg_left hr' (show 0 ≤ (2:ℝ)^r * Real.log Y from
    mul_nonneg (by positivity) (Real.log_natCast_nonneg Y))
  linarith [mul_nonneg (show 0 ≤ (2:ℝ)^r by positivity) (Real.log_natCast_nonneg Y)]

private lemma moment_estimate {r Y W e : ℕ} (hr : 0 < r) (hy : 1 < Y)
    (hz : 1 ≤ profileUnit W Y)
    (hf : ∀ j : Fin r, let F := scaleFactor (sievePrimes W e (Y ^ (2 ^ r))) Y j
                       profileUnit W Y * 2 ^ j.val ≤ F ∧ F ≤ 27 * profileUnit W Y * 2 ^ j.val)
    (hp : ∀ p ∈ sievePrimes W e (Y ^ (2 ^ r)), 8 * 2 ^ r ≤ p)
    (hd : ∑ p ∈ sievePrimes W e (Y ^ (2 ^ r)), localLoss (2 ^ r) p ≤ 1 / 100) :
    let P := sievePrimes W e (Y ^ (2 ^ r))
    ∃ J : ℝ, 1 ≤ J ∧ profileMoment P (sieveRadius r Y) Y r (∅ : Finset (Fin (2 ^ r))) ≤
      2 * J ^ (2 ^ r : ℕ) ∧ ∀ i : Fin (2 ^ r),
        J ^ (2 ^ r : ℕ) * (r : ℝ) ^ 2 * profileUnit W Y / 864 ≤
          profileMoment P (sieveRadius r Y) Y r {i} := by
  let P := sievePrimes W e (Y ^ (2 ^ r))
  let F : Fin r → ℝ := scaleFactor P Y
  let J := ordinaryMass F
  let z := profileUnit W Y
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have hy' : 0 < Y := by omega
  have hR := le_sieveRadius hr hy'
  obtain ⟨hj,hu,hi,hc⟩ := scale_masses hr F hz'.le (fun j ↦ (hf j).1) (fun j ↦ (hf j).2)
  have hj' : 1 ≤ J := hz.trans hj
  have hP (p : ℕ) (h : p ∈ P) : p.Prime ∧ 8 * Fintype.card (Fin (2 ^ r)) ≤ p ∧
      p ≤ sieveRadius r Y := by
    obtain ⟨hl,hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp (mem_erase.mp h).2).1
    exact ⟨hpr, by simpa using hp p h, hl.trans hR⟩
  have hcost : 4 * (r : ℝ) * (27 * z) ≤ J * (108 * r) := by
    linarith [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) r)]
  have hb (S : Finset (Fin (2 ^ r))) (hs : S.card ≤ 1) :=
    profileMoment_bounds hy' (hy.trans_le ((Nat.le_self_pow (by positivity) Y).trans hR)) hP hs
      (by simpa using hd) (hc.trans hcost) (budget hr hs)
  refine ⟨J,hj',?_,?_⟩
  · simpa [J,F,P] using (hb ∅ (by simp)).1
  intro i
  refine le_trans ?_ (hb {i} (by simp)).2
  have hm : ∏ j : Fin (2 ^ r), (if j ∈ ({i} : Finset _) then selectedMass F else J) =
      selectedMass F * J ^ (2 ^ r - 1 : ℕ) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    simp [prod_ite_of_false, card_erase_of_mem]
  change _ ≤ (∏ j, if j ∈ ({i} : Finset _) then selectedMass F else J) / 2
  rw [hm]
  have hk : (2 ^ r : ℕ) = 2 ^ r - 1 + 1 :=
    (Nat.sub_add_cancel (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))).symm
  have he : J ^ (2 ^ r : ℕ) = J ^ (2 ^ r - 1 : ℕ) * J := by
    rw [← pow_succ, ← hk]
  rw [he]
  have hj0 : 0 < J := lt_of_lt_of_le zero_lt_one hj'
  have hj1 : J ≤ 432 * z := by linarith
  calc
    _ ≤ J ^ (2 ^ r - 1 : ℕ) * (432 * z) * (r : ℝ) ^ 2 * z / 864 := by gcongr
    _ = (r : ℝ) ^ 2 * z ^ 2 * J ^ (2 ^ r - 1 : ℕ) / 2 := by ring
    _ ≤ _ := by gcongr

/-- Uniform gain after conditioning on one of `2^r` prime shifts. For a fixed positive
number `r` of scales one can pre-sieve all primes through a fixed `D`. For every fixed
positive multiple `W` of these primes, and every sufficiently large `Y`, one may omit any
one prime `e` from the remaining primes up to `Y^(2^r)`. The ordinary model mass is at
most twice a common normalization `J ≥ 1`. For each selected slot the mass is at least
`J c r² (φ(W)/W) log Y` with an absolute constant `c > 0`. -/
public theorem profile_gain :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 0 < r → ∃ D : ℕ, ∀ W : ℕ, 0 < W →
      (∀ p : ℕ, p.Prime → p ≤ D → p ∣ W) →
      ∀ᶠ Y : ℕ in atTop, ∀ e : ℕ, e.Prime →
        let P := sievePrimes W e (Y ^ (2 ^ r))
        let R := sieveRadius r Y
        ∃ J : ℝ, 1 ≤ J ∧ profileMoment P R Y r (∅ : Finset (Fin (2 ^ r))) ≤ 2 * J ∧
          ∀ i : Fin (2 ^ r), J * c * (r : ℝ) ^ 2 * (W.totient / (W : ℝ)) * Real.log Y ≤
            profileMoment P R Y r {i} := by
  have hc : 0 < lowerConstant := Real.exp_pos _
  refine ⟨lowerConstant / 864, by positivity, fun r hr ↦ ?_⟩
  obtain ⟨D,hD⟩ := exists_loss_cutoff (2 ^ r)
  refine ⟨max D (8 * 2 ^ r),fun W hW hw ↦ ?_⟩
  filter_upwards [eventually_gt_atTop 1, unit_large W, scale_bounds r W] with Y hy hz hf
  intro e _
  let P := sievePrimes W e (Y ^ (2 ^ r))
  have hp (p : ℕ) (h : p ∈ P) : max D (8 * 2 ^ r) < p := by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp (mem_erase.mp h).2
    have hpr := (Nat.mem_primesLE.mp h1).2
    exact lt_of_not_ge fun hl ↦ h2 (Nat.mem_primeFactors.mpr ⟨hpr,hw p hpr hl,hW.ne'⟩)
  obtain ⟨J,hj,hu,hl⟩ := moment_estimate hr hy hz (hf e)
    (fun p h ↦ (le_max_right ..).trans (hp p h).le)
    (hD P fun p h ↦ (le_max_left ..).trans_lt (hp p h))
  refine ⟨J ^ (2 ^ r : ℕ), one_le_pow₀ hj, hu, fun i ↦ le_trans ?_ (hl i)⟩
  unfold profileUnit
  have hlog := Real.log_natCast_nonneg Y
  have hj' : 0 < J := zero_lt_one.trans_le hj
  calc
    _ ≤ J ^ (2 ^ r : ℕ) * (lowerConstant / 864) * (r : ℝ) ^ 2 * density W *
        Real.log Y := by gcongr; exact density_lower hW
    _ = _ := by ring

end MathlibExt.NumberTheory.PrimeClusters
