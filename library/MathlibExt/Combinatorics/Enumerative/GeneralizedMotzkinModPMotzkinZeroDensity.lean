/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
public import MathlibExt.Data.Set.Density
import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Count
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.CentralTrinomialPrimeSymmetry
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP


/-!
# Density of Motzkin zeros modulo a prime

The theorem `motzkin_zero_density` describes the natural density of Motzkin zeros for a
prime modulus. Its two cases distinguish whether a central trinomial coefficient at an
index below the prime vanishes. The nonvanishing case assumes the prime is greater than two
and includes a lower bound for the density.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Corollary 4. The paper's conjecture-conditional middle clause is
omitted.
-/

open Filter Topology

private theorem density_count_iff (P : ℕ → Prop) [DecidablePred P] (a : ℝ) :
    ({n | P n} : Set ℕ).HasDensity a ↔
      Tendsto (fun N : ℕ => (Nat.count P N : ℝ) / N) atTop (𝓝 a) := by
  rw [Set.hasDensity_nat_iff]
  have hcards (n : ℕ) : ({n | P n} ∩ Set.Iio n).ncard = Nat.count P n := by
    rw [Nat.count_eq_card_filter_range]
    have heq : {n | P n} ∩ Set.Iio n = ↑((Finset.range n).filter P) := by
      ext i
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_range]
      exact and_comm
    rw [heq, Set.ncard_coe_finset]
  simp only [hcards]

private theorem count_nonzero_digits {R : Type*} [MulZeroClass R] [DecidableEq R]
    (b r : ℕ) (hb : 0 < b) (hr : r < b) (f : ℕ → R)
    (hstep : ∀ n, f n = f (n / b) * f (n % b)) (hr0 : f r = 0) (k : ℕ) :
    Nat.count (fun n => f n ≠ 0) (b ^ k) ≤ (b - 1) ^ k := by
  classical
  induction k with
  | zero => simpa using Nat.count_le (fun n => f n ≠ 0) (n := 1)
  | succ k ih =>
    let s := (Finset.range (b ^ k)).filter (fun n => f n ≠ 0)
    let t := (Finset.range b).erase r
    have hcard : ((Finset.range (b ^ (k + 1))).filter (fun n => f n ≠ 0)).card ≤
        (s ×ˢ t).card := by
      apply Finset.card_le_card_of_injOn (fun n => (n / b, n % b))
      · intro n hn
        obtain ⟨hn, hf⟩ := Finset.mem_filter.mp hn
        have hn' : n / b < b ^ k := by
          rw [Nat.div_lt_iff_lt_mul hb]
          simpa [pow_succ] using Finset.mem_range.mp hn
        have hq : f (n / b) ≠ 0 := by
          intro hz
          apply hf
          rw [hstep, hz, zero_mul]
        have hd : n % b ≠ r := by
          intro hz
          apply hf
          rw [hstep, hz, hr0, mul_zero]
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hn', hq⟩,
          Finset.mem_erase.mpr ⟨hd, Finset.mem_range.mpr (Nat.mod_lt n hb)⟩⟩
      · intro m _ n _ h
        have hq := congrArg Prod.fst h
        have hr := congrArg Prod.snd h
        dsimp only at hq hr
        have hm := Nat.div_add_mod' m b
        have hn := Nat.div_add_mod' n b
        rw [hq, hr] at hm
        exact hm.symm.trans hn
    have ht : t.card = b - 1 := by
      simp [t, Finset.card_erase_of_mem, Finset.mem_range.mpr hr]
    rw [Nat.count_eq_card_filter_range]
    calc
      _ ≤ (s ×ˢ t).card := hcard
      _ = Nat.count (fun n => f n ≠ 0) (b ^ k) * (b - 1) := by
        rw [Finset.card_product, ht, Nat.count_eq_card_filter_range]
      _ ≤ (b - 1) ^ k * (b - 1) := Nat.mul_le_mul_right _ ih
      _ = (b - 1) ^ (k + 1) := (pow_succ _ _).symm

private theorem density_zero_of_power_bound
    (S : Set ℕ) [DecidablePred (fun n => n ∈ S)] (b a c d : ℕ) (hb : 1 < b) (ha : a < b)
    (hbound : ∀ k, Nat.count (fun n => n ∈ S) (b ^ k) ≤ c * a ^ k + d) :
    S.HasDensity 0 := by
  classical
  have hlog : Tendsto (Nat.log b) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (b ^ k)] with n hn
    exact Nat.le_log_of_pow_le hb hn
  have hbR : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_lt_of_lt hb)
  have hr0 : (0 : ℝ) ≤ (a : ℝ) / b := div_nonneg (Nat.cast_nonneg _) hbR.le
  have hr1 : (a : ℝ) / b < 1 := by
    rw [div_lt_one hbR]
    exact_mod_cast ha
  have ht : Tendsto (fun n : ℕ => (c : ℝ) * a * ((a : ℝ) / b) ^ Nat.log b n +
      (d : ℝ) / n) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hlog
    simpa using hpow.const_mul ((c : ℝ) * a) |>.add
      (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
  change ({n | n ∈ S} : Set ℕ).HasDensity 0
  rw [density_count_iff]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hsmall : (b : ℝ) ^ Nat.log b n ≤ n := by
      exact_mod_cast Nat.pow_log_le_self b (by omega : n ≠ 0)
    have hbig : n ≤ b ^ (Nat.log b n + 1) := (Nat.lt_pow_succ_log_self hb n).le
    have hc := (Nat.count_monotone (fun n => n ∈ S) hbig).trans (hbound _)
    have hcR : (Nat.count (fun n => n ∈ S) n : ℝ) ≤ c * (a : ℝ) ^ (Nat.log b n + 1) + d := by
      exact_mod_cast hc
    calc
      _ ≤ ((c : ℝ) * a ^ (Nat.log b n + 1) + d) / n :=
        div_le_div_of_nonneg_right hcR hnR.le
      _ = (c : ℝ) * a ^ (Nat.log b n + 1) / n + (d : ℝ) / n := by ring
      _ ≤ (c : ℝ) * a ^ (Nat.log b n + 1) / (b : ℝ) ^ Nat.log b n + (d : ℝ) / n := by
        exact add_le_add (div_le_div_of_nonneg_left (by positivity)
          (by positivity) hsmall) le_rfl
      _ = _ := by rw [pow_succ, div_pow]; ring

private theorem density_complement (S : Set ℕ) (α : ℝ) (h : S.HasDensity α) :
    Sᶜ.HasDensity (1 - α) := by
  classical
  have hcount := (density_count_iff (fun n => n ∈ S) α).mp h
  apply (density_count_iff (fun n => n ∉ S) (1 - α)).mpr
  refine (tendsto_const_nhds.sub hcount).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hc : Nat.count (fun i => i ∈ S) n + Nat.count (fun i => i ∉ S) n = n := by
    simp only [Nat.count_eq_card_filter_range,
      Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hcR : (Nat.count (fun i => i ∈ S) n : ℝ) + Nat.count (fun i => i ∉ S) n = n := by
    exact_mod_cast hc
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hn0]
  linarith

namespace MetaMathlibExt

private theorem centralTrinomial_mul_add_mod (p q d : ℕ) (hp : p.Prime) (hd : d < p) :
    (centralTrinomial 1 1 (q * p + d) : ZMod p) =
      centralTrinomial 1 1 q * centralTrinomial 1 1 d := by
  let f (n : ℕ) : ZMod p := centralTrinomial 1 1 n
  change f (q * p + d) = f q * f d
  by_cases hq : q = 0
  · subst q
    have h0 : centralTrinomial 1 1 0 = 1 := by
      simpa using congrArg (fun l : List ℤ => l[0]!) centralTrinomial_one_one_values
    simp [f, h0]
  · have h := (constantTerm_linearLaurent_pow_digits 1 1 1 1 1 p (q * p + d) hp).2
    have hq' := (constantTerm_linearLaurent_pow_digits 1 1 1 1 1 p q hp).2
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_list_prod, List.map_map] at h hq'
    change f (q * p + d) = ((Nat.digits p (q * p + d)).map f).prod at h
    change f q = ((Nat.digits p q).map f).prod at hq'
    rw [show q * p + d = d + p * q by ring,
      Nat.digits_add p hp.one_lt d q hd (Or.inr hq), List.map_cons, List.prod_cons,
      ← hq'] at h
    simpa only [Nat.add_comm, Nat.mul_comm, mul_comm] using h

private theorem motzkin_density_one_proof (p : ℕ) (hp : p.Prime)
    (hzero : ∃ r < p, centralTrinomial 1 1 r ≡ 0 [ZMOD p]) :
    ({n | generalizedMotzkin 1 1 n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let f (n : ℕ) : ZMod p := centralTrinomial 1 1 n
  have hv := centralTrinomial_one_one_values
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    obtain ⟨r, hr, hz⟩ := hzero
    interval_cases r
    · have h : centralTrinomial 1 1 0 = 1 := by
        simpa using congrArg (fun l : List ℤ => l[0]!) hv
      rw [h] at hz
      exact absurd hz (by decide)
    · have h : centralTrinomial 1 1 1 = 1 := by
        simpa using congrArg (fun l : List ℤ => l[1]!) hv
      rw [h] at hz
      exact absurd hz (by decide)
  have htwo : (2 : ZMod p) ≠ 0 :=
    Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have hstep (n : ℕ) : f n = f (n / p) * f (n % p) := by
    simpa only [f, Nat.div_add_mod'] using
      centralTrinomial_mul_add_mod p (n / p) (n % p) hp (Nat.mod_lt n hp.pos)
  obtain ⟨r, hr, hr0⟩ := hzero
  have hr0' : f r = 0 := by
    simpa only [f, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero] using hr0
  have hcounts := count_nonzero_digits p r hp.pos hr f hstep hr0'
  let P (n : ℕ) := f n ≠ 0
  let Q (n : ℕ) := ¬(generalizedMotzkin 1 1 n ≡ 0 [ZMOD p])
  have hcover (n : ℕ) (hn : Q n) : P n ∨ P (n + 1) ∨ P (n + 2) := by
    by_contra h
    have h0 : f n = 0 := by tauto
    have h1 : f (n + 1) = 0 := by tauto
    have h2 : f (n + 2) = 0 := by tauto
    have hrel := congrArg (Int.castRingHom (ZMod p))
      (generalizedMotzkin_centralTrinomial_relation 1 1 n)
    norm_num at hrel
    change 2 * (generalizedMotzkin 1 1 n : ZMod p) =
      3 * f n + 2 * f (n + 1) - f (n + 2) at hrel
    rw [h0, h1, h2] at hrel
    have hm : (generalizedMotzkin 1 1 n : ZMod p) = 0 := by
      apply (mul_eq_zero.mp (by simpa using hrel)).resolve_left htwo
    apply hn
    simpa only [← ZMod.intCast_eq_intCast_iff, Int.cast_zero] using hm
  have hbound (k : ℕ) : Nat.count Q (p ^ k) ≤ 3 * (p - 1) ^ k + 3 := by
    have hshift (i : ℕ) : Nat.count (fun n => P (n + i)) (p ^ k) ≤ (p - 1) ^ k + i := by
      have hadd := Nat.count_add' P (p ^ k) i
      have hadd' := Nat.count_add P (p ^ k) i
      have hi := Nat.count_le (fun n => P (p ^ k + n)) (n := i)
      have hk := hcounts k
      change Nat.count P (p ^ k) ≤ (p - 1) ^ k at hk
      omega
    have hU : ((Finset.range (p ^ k)).filter
        (fun n => P n ∨ P (n + 1) ∨ P (n + 2))) =
        ((Finset.range (p ^ k)).filter P) ∪
          (((Finset.range (p ^ k)).filter (fun n => P (n + 1))) ∪
          ((Finset.range (p ^ k)).filter (fun n => P (n + 2)))) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    have hcard := Finset.card_union_le ((Finset.range (p ^ k)).filter P)
      (((Finset.range (p ^ k)).filter (fun n => P (n + 1))) ∪
        ((Finset.range (p ^ k)).filter (fun n => P (n + 2))))
    have hcard' := Finset.card_union_le ((Finset.range (p ^ k)).filter (fun n => P (n + 1)))
      ((Finset.range (p ^ k)).filter (fun n => P (n + 2)))
    have hQ := Nat.count_mono_left (n := p ^ k) (fun n _ => hcover n)
    simp only [Nat.count_eq_card_filter_range] at hQ
    rw [hU] at hQ
    have h1 := hshift 1
    have h2 := hshift 2
    have h0 := hcounts k
    simp only [Nat.count_eq_card_filter_range] at h1 h2 h0
    change ((Finset.range (p ^ k)).filter P).card ≤ (p - 1) ^ k at h0
    rw [Nat.count_eq_card_filter_range]
    omega
  have hd : ({n | Q n} : Set ℕ).HasDensity 0 :=
    density_zero_of_power_bound {n | Q n} p (p - 1) 3 3 hp.one_lt
      (Nat.sub_lt hp.pos (by decide)) hbound
  simpa only [Set.compl_ofPred, not_not, sub_zero, Q] using
    density_complement {n | Q n} 0 hd

end MetaMathlibExt

private theorem ratio_count_mul_base {R : Type*} [CommRing R] [NoZeroDivisors R]
    [DecidableEq R] (f : ℕ → R) (b : ℕ) (hb : 1 < b)
    (hf0 : f 0 = 1) (hne : ∀ n, f n ≠ 0)
    (happ : ∀ q d, d < b → f (q * b + d) = f q * f d) (e : R) (N : ℕ) :
    Nat.count (fun n => f (n + 1) = e * f n) (N * b) =
      N * Nat.count (fun n => f (n + 1) = e * f n) (b - 1) +
      Nat.count (fun n => f (n + 1) = (e * f (b - 1)) * f n) N := by
  let P (n : ℕ) := f (n + 1) = e * f n
  let Q (n : ℕ) := f (n + 1) = (e * f (b - 1)) * f n
  have hlow (q d : ℕ) (hd : d < b - 1) : P (q * b + d) ↔ P d := by
    dsimp only [P]
    rw [show q * b + d + 1 = q * b + (d + 1) by omega,
      happ q (d + 1) (by omega), happ q d (by omega)]
    rw [mul_left_comm e (f q) (f d), mul_right_inj' (hne q)]
  have hlast (q : ℕ) : P (q * b + (b - 1)) ↔ Q q := by
    dsimp only [P, Q]
    rw [show q * b + (b - 1) + 1 = (q + 1) * b + 0 by
      simp only [add_mul, one_mul, add_zero]; omega,
      happ (q + 1) 0 (by omega), hf0, mul_one,
      happ q (b - 1) (by omega)]
    simp only [mul_comm, mul_left_comm]
  have hblock (q : ℕ) : Nat.count (fun n => P (q * b + n)) b =
      Nat.count P (b - 1) + if Q q then 1 else 0 := by
    conv_lhs => arg 2; rw [show b = (b - 1) + 1 by omega]
    rw [Nat.count_succ]
    have hsmall : Nat.count (fun n => P (q * b + n)) (b - 1) = Nat.count P (b - 1) := by
      simp only [Nat.count_eq_card_filter_range]
      congr 1
      exact Finset.filter_congr fun n hn => hlow q n (Finset.mem_range.mp hn)
    simp only [hsmall, hlast]
  change Nat.count P (N * b) = N * Nat.count P (b - 1) + Nat.count Q N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [add_mul, one_mul, Nat.count_add, ih, hblock, Nat.count_succ]
    ring

private theorem density_of_count_recurrence
    (P : ℕ → Prop) [DecidablePred P] (b c : ℕ) (hb : 1 < b)
    (hrec : ∀ N, Nat.count P (N * b) = N * c + Nat.count P N) :
    ({n | P n} : Set ℕ).HasDensity ((c : ℝ) / (b - 1 : ℝ)) := by
  have hc : c ≤ b - 1 := by
    have h1 := hrec 1
    have h2 := hrec b
    have hle := Nat.count_le P (n := b * b)
    simp only [one_mul] at h1
    rw [h1] at h2
    by_contra h
    have hbc : b ≤ c := by omega
    nlinarith
  let D : ℝ := (c : ℝ) / ((b : ℝ) - 1)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hD1 : D ≤ 1 := by
    dsimp only [D]
    rw [div_le_one (by linarith)]
    have hcR : (c : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc
    simpa only [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] using hcR
  have hDc : D * ((b : ℝ) - 1) = c := by
    dsimp only [D]
    exact div_mul_cancel₀ _ (by linarith)
  have hblock (k N : ℕ) : (Nat.count P (N * b ^ k) : ℝ) =
      D * ((N : ℝ) * (b : ℝ) ^ k - N) + Nat.count P N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, hrec, Nat.cast_add, Nat.cast_mul, ih]
      push_cast
      rw [pow_succ]
      linear_combination -(N : ℝ) * (b : ℝ) ^ k * hDc
  have hestimate (k n : ℕ) (hn : 0 < n) :
      |(Nat.count P n : ℝ) / n - D| ≤
        (((b : ℝ) ^ k + 1) / n) + 1 / (b : ℝ) ^ k := by
    let L := b ^ k
    let q := n / L
    have hL0 : 0 < L := by dsimp [L]; positivity
    have hL0R : (0 : ℝ) < L := by exact_mod_cast hL0
    have hn0R : (0 : ℝ) < n := by exact_mod_cast hn
    have hqn : q * L ≤ n := Nat.div_mul_le_self n L
    have hnq : n ≤ (q + 1) * L := by
      have hmod := Nat.mod_lt n hL0
      have hdiv := Nat.div_add_mod' n L
      dsimp only [q]
      nlinarith
    have hcountlo := Nat.count_monotone P hqn
    have hcounthi := Nat.count_monotone P hnq
    have hlo := hblock k q
    have hhi := hblock k (q + 1)
    have hqle : (q : ℝ) * L ≤ n := by exact_mod_cast hqn
    have hnle : (n : ℝ) ≤ ((q : ℝ) + 1) * L := by exact_mod_cast hnq
    have hc0 : (0 : ℝ) ≤ Nat.count P q := Nat.cast_nonneg _
    have hc1 : (Nat.count P (q + 1) : ℝ) ≤ (q : ℝ) + 1 := by
      exact_mod_cast Nat.count_le P (n := q + 1)
    have hcL : (Nat.count P (q * L) : ℝ) ≤ Nat.count P n := by exact_mod_cast hcountlo
    have hcU : (Nat.count P n : ℝ) ≤ Nat.count P ((q + 1) * L) := by exact_mod_cast hcounthi
    have hLeq : (L : ℝ) = (b : ℝ) ^ k := by dsimp [L]; norm_cast
    rw [← hLeq] at hlo hhi
    push_cast at hhi
    have hdiff : |(Nat.count P n : ℝ) - n * D| ≤ (L : ℝ) + q + 1 := by
      apply abs_le.mpr
      constructor
      · nlinarith [mul_nonneg hD0 (sub_nonneg.mpr hnle),
          mul_nonneg (sub_nonneg.mpr hD1) (Nat.cast_nonneg q),
          mul_nonneg (sub_nonneg.mpr hD1) hL0R.le]
      · nlinarith [mul_nonneg hD0 (sub_nonneg.mpr hqle),
          mul_nonneg (sub_nonneg.mpr hD1) hL0R.le]
    have hqdiv : (q : ℝ) ≤ (n : ℝ) / L := (le_div_iff₀ hL0R).mpr hqle
    rw [show (Nat.count P n : ℝ) / n - D =
      ((Nat.count P n : ℝ) - n * D) / n by field_simp, abs_div, abs_of_pos hn0R]
    calc
      _ ≤ ((L : ℝ) + q + 1) / n := div_le_div_of_nonneg_right hdiff hn0R.le
      _ ≤ ((L : ℝ) + (n : ℝ) / L + 1) / n := by gcongr
      _ = ((b : ℝ) ^ k + 1) / n + 1 / (b : ℝ) ^ k := by
        rw [← hLeq]
        field_simp
        ring
  have ht : Tendsto (fun n : ℕ => (Nat.count P n : ℝ) / n) atTop (𝓝 D) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hpow : Tendsto (fun k : ℕ => 1 / (b : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (b : ℝ)⁻¹)
          (by simpa using (inv_lt_one₀ hb0).mpr hb1)
    obtain ⟨k, hk⟩ := ((tendsto_order.mp hpow).2 (ε / 2) (by linarith)).exists
    have hsmall := (tendsto_order.mp
      (tendsto_const_div_atTop_nhds_zero_nat ((b : ℝ) ^ k + 1))).2 (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
    refine ⟨max N 1, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact (hestimate k n (by omega)).trans_lt (by linarith [hN n (by omega)])
  rw [density_count_iff]
  simpa only [D] using ht

private theorem ratio_density {R : Type*} [CommRing R] [NoZeroDivisors R] [DecidableEq R]
    (f : ℕ → R) (b : ℕ) (hb : 1 < b) (hf0 : f 0 = 1) (hne : ∀ n, f n ≠ 0)
    (happ : ∀ q d, d < b → f (q * b + d) = f q * f d)
    (hsq : f (b - 1) * f (b - 1) = 1) (e : R) :
    ({n | f (n + 1) = e * f n} : Set ℕ).HasDensity
      (((b : ℝ) * Nat.count (fun n => f (n + 1) = e * f n) (b - 1) +
          Nat.count (fun n => f (n + 1) = (e * f (b - 1)) * f n) (b - 1)) /
        ((b : ℝ) ^ 2 - 1)) := by
  have hrec (N : ℕ) : Nat.count (fun n => f (n + 1) = e * f n) (N * (b * b)) =
      N * (b * Nat.count (fun n => f (n + 1) = e * f n) (b - 1) +
        Nat.count (fun n => f (n + 1) = (e * f (b - 1)) * f n) (b - 1)) +
      Nat.count (fun n => f (n + 1) = e * f n) N := by
    rw [show N * (b * b) = (N * b) * b by ring,
      ratio_count_mul_base f b hb hf0 hne happ e,
      ratio_count_mul_base f b hb hf0 hne happ (e * f (b - 1))]
    have he : (e * f (b - 1)) * f (b - 1) = e := by rw [mul_assoc, hsq, mul_one]
    simp only [he]
    ring
  have hd := density_of_count_recurrence (fun n => f (n + 1) = e * f n) (b * b)
    (b * Nat.count (fun n => f (n + 1) = e * f n) (b - 1) +
      Nat.count (fun n => f (n + 1) = (e * f (b - 1)) * f n) (b - 1))
    (by nlinarith) hrec
  push_cast at hd
  simpa only [pow_two] using hd

namespace MetaMathlibExt

private theorem trinomial_reflection_scaled (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (k : ℕ) (hk : k < p) :
    (centralTrinomial 1 1 (p - 1 - k) : ZMod p) * (-3 : ZMod p) ^ k =
      (centralTrinomial 1 1 (p - 1) : ZMod p) * centralTrinomial 1 1 k := by
  let : Fact p.Prime := ⟨hp⟩
  let f (n : ℕ) : ZMod p := centralTrinomial 1 1 n
  let h := (p - 1) / 2
  have hpodd := hp.odd_of_ne_two (ne_of_gt hp2)
  have hph : p - 1 = 2 * h := by dsimp only [h]; obtain ⟨m, hm⟩ := hpodd; omega
  have h0 : centralTrinomial 1 1 0 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[0]!) centralTrinomial_one_one_values
  have ht := centralTrinomial_mod_prime_symmetry 1 1 p 0 hp hp2 (by omega)
  rw [Nat.sub_zero, Nat.sub_zero, h0, ← ZMod.intCast_eq_intCast_iff] at ht
  norm_num at ht
  change f (p - 1) = (-3 : ZMod p) ^ h at ht
  change f (p - 1 - k) * (-3 : ZMod p) ^ k = f (p - 1) * f k
  by_cases hkh : k ≤ h
  · have hs := centralTrinomial_mod_prime_symmetry 1 1 p k hp hp2 hkh
    rw [← ZMod.intCast_eq_intCast_iff] at hs
    norm_num at hs
    change f (p - 1 - k) = (-3 : ZMod p) ^ (h - k) * f k at hs
    rw [hs, ht]
    have he : h - k + k = h := Nat.sub_add_cancel hkh
    calc
      _ = (-3 : ZMod p) ^ ((h - k) + k) * f k := by rw [pow_add]; ring
      _ = _ := by rw [he]
  · let j := p - 1 - k
    have hj : j ≤ h := by dsimp only [j]; omega
    have hs := centralTrinomial_mod_prime_symmetry 1 1 p j hp hp2 hj
    have hi : p - 1 - j = k := by dsimp only [j]; omega
    rw [hi, ← ZMod.intCast_eq_intCast_iff] at hs
    norm_num at hs
    change f k = (-3 : ZMod p) ^ (h - j) * f j at hs
    have he : h + (h - j) = k := by dsimp only [j]; omega
    rw [ht, hs, ← mul_assoc, ← pow_add, he]
    ring

end MetaMathlibExt

private theorem ratio_count_reflection {R : Type*} [CommRing R] [NoZeroDivisors R]
    [DecidableEq R] (f : ℕ → R) (b : ℕ) (hb : 1 < b) (D t e : R)
    (hD : D ≠ 0) (ht : t ≠ 0) (he : e * e = 1)
    (hmirror : ∀ k < b, f (b - 1 - k) * D ^ k = t * f k) :
    Nat.count (fun n => f (n + 1) = e * f n) (b - 1) =
      Nat.count (fun n => f (n + 1) = (D * e) * f n) (b - 1) := by
  have hiff (m : ℕ) (hm : m < b - 1) :
      f (b - 2 - m + 1) = (D * e) * f (b - 2 - m) ↔ f (m + 1) = e * f m := by
    have h1 := hmirror m (by omega)
    have h2 := hmirror (m + 1) (by omega)
    have hi1 : b - 2 - m + 1 = b - 1 - m := by omega
    have hi2 : b - 1 - (m + 1) = b - 2 - m := by omega
    rw [hi2] at h2
    have hh1 : f (b - 2 - m + 1) * D ^ (m + 1) = (D * t) * f m := by
      rw [hi1, pow_succ]
      calc
        _ = D * (f (b - 1 - m) * D ^ m) := by ring
        _ = _ := by rw [h1]; ring
    have hh2 : ((D * e) * f (b - 2 - m)) * D ^ (m + 1) = (D * t) * (e * f (m + 1)) := by
      calc
        _ = D * e * (f (b - 2 - m) * D ^ (m + 1)) := by ring
        _ = _ := by rw [h2]; ring
    rw [← mul_left_inj' (pow_ne_zero (m + 1) hD), hh1, hh2,
      mul_right_inj' (mul_ne_zero hD ht)]
    constructor
    · intro h
      calc
        f (m + 1) = (e * e) * f (m + 1) := by rw [he, one_mul]
        _ = e * f m := by rw [mul_assoc, ← h]
    · intro h
      rw [h, ← mul_assoc, he, one_mul]
  simp only [Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun m _ => b - 2 - m)
  · intro m hm
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (hiff m (Finset.mem_range.mp hm)).mpr he⟩
  · intro m hm n hn h
    have hm' := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    have hn' := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    omega
  · intro n hn
    obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
    have hn' := Finset.mem_range.mp hn
    refine ⟨b - 2 - n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    apply (hiff (b - 2 - n) (by omega)).mp
    simpa only [show b - 2 - (b - 2 - n) = n by omega] using he

namespace MetaMathlibExt

private theorem motzkin_count_base
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hdisc : ¬((1 : ℤ) ^ 2 - 4 * 1 ^ 2 ≡ 0 [ZMOD p]))
    (hT : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p]))
    (happ : ∀ q d, d < p → (centralTrinomial 1 1 (q * p + d) : ZMod p) =
      (centralTrinomial 1 1 q : ZMod p) * centralTrinomial 1 1 d) (N : ℕ) :
    Nat.count (fun n => generalizedMotzkin 1 1 n ≡ 0 [ZMOD p]) (N * p) =
      N * Nat.count (fun n => generalizedMotzkin 1 1 n ≡ 0 [ZMOD p]) (p - 2) +
      Nat.count (fun n => (centralTrinomial 1 1 (n + 1) : ZMod p) =
        (centralTrinomial 1 1 (p - 1) : ZMod p) * centralTrinomial 1 1 n) N +
      Nat.count (fun n => (centralTrinomial 1 1 (n + 1) : ZMod p) =
        (-3 : ZMod p) * centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 n) N := by
  let : Fact p.Prime := ⟨hp⟩
  let f (n : ℕ) : ZMod p := centralTrinomial 1 1 n
  let P (n : ℕ) := generalizedMotzkin 1 1 n ≡ 0 [ZMOD p]
  let U (n : ℕ) := f (n + 1) = f (p - 1) * f n
  let W (n : ℕ) := f (n + 1) = (-3 : ZMod p) * f (p - 1) * f n
  have hv := centralTrinomial_one_one_values
  have hf0 : f 0 = 1 := by
    have h : centralTrinomial 1 1 0 = 1 := by
      simpa using congrArg (fun l : List ℤ => l[0]!) hv
    simp [f, h]
  have hf1 : f 1 = 1 := by
    have h : centralTrinomial 1 1 1 = 1 := by
      simpa using congrArg (fun l : List ℤ => l[1]!) hv
    simp [f, h]
  have ht : (2 : ZMod p) ≠ 0 := fun h =>
    (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hrec : 3 * f (p - 2) + 2 * f (p - 1) = f (p - 1) := by
    have h := congrArg (Int.castRingHom (ZMod p)) (centralTrinomial_recurrence 1 1 (p - 2))
    have hi1 : p - 2 + 1 = p - 1 := by omega
    have hi2 : p - 2 + 2 = p := by omega
    have hc : ((p - 2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub hp2.le, ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
    norm_num [hi1, hi2, hc] at h
    change 0 = -f (p - 1) + -(3 * f (p - 2)) at h
    linear_combination h
  have hboundary (q : ℕ) :
      (P (q * p + (p - 2)) ↔ U q) ∧ (P (q * p + (p - 1)) ↔ W q) := by
    have hrel (n : ℕ) : 2 * (generalizedMotzkin 1 1 n : ZMod p) =
        3 * f n + 2 * f (n + 1) - f (n + 2) := by
      have h := congrArg (Int.castRingHom (ZMod p))
        (generalizedMotzkin_centralTrinomial_relation 1 1 n)
      norm_num at h
      exact h
    have h1 := hrel (q * p + (p - 2))
    have h2 := hrel (q * p + (p - 1))
    have hi1 : q * p + (p - 2) + 1 = q * p + (p - 1) := by omega
    have hi2 : q * p + (p - 2) + 2 = (q + 1) * p + 0 := by
      simp only [add_mul, one_mul, add_zero]; omega
    have hi3 : q * p + (p - 1) + 1 = (q + 1) * p + 0 := by
      simp only [add_mul, one_mul, add_zero]; omega
    have hi4 : q * p + (p - 1) + 2 = (q + 1) * p + 1 := by
      simp only [add_mul, one_mul]; omega
    change ∀ q d, d < p → f (q * p + d) = f q * f d at happ
    rw [hi1, hi2, happ q (p - 2) (by omega), happ q (p - 1) (by omega),
      happ (q + 1) 0 hp.pos, hf0, mul_one] at h1
    have hk : 3 * (f q * f (p - 2)) + 2 * (f q * f (p - 1)) = f q * f (p - 1) := by
      linear_combination f q * hrec
    rw [hk] at h1
    rw [hi3, hi4, happ q (p - 1) (by omega), happ (q + 1) 0 hp.pos,
      happ (q + 1) 1 hp.one_lt, hf0, hf1, mul_one] at h2
    constructor
    · dsimp only [P, U]
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero, ← mul_eq_zero_iff_left ht, h1,
        sub_eq_zero, eq_comm, mul_comm]
    · dsimp only [P, W]
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero, ← mul_eq_zero_iff_left ht, h2]
      constructor <;> intro h <;> linear_combination h
  have hblock (q : ℕ) : Nat.count (fun n => P (q * p + n)) p =
      Nat.count P (p - 2) + (if U q then 1 else 0) + (if W q then 1 else 0) := by
    have hsmall : Nat.count (fun n => P (q * p + n)) (p - 2) = Nat.count P (p - 2) := by
      simp only [Nat.count_eq_card_filter_range]
      congr 1
      apply Finset.filter_congr
      intro n hn
      exact generalizedMotzkin_zero_digit_below_prime_minus_two 1 1 p q n (q * p + n)
        hp hp2 hdisc hT (Finset.mem_range.mp hn) rfl
    conv_lhs => arg 2; rw [show p = (p - 2) + 1 + 1 by omega]
    rw [Nat.count_succ, Nat.count_succ, hsmall]
    have hi : p - 2 + 1 = p - 1 := by omega
    simp only [hi, (hboundary q).1, (hboundary q).2]
  change Nat.count P (N * p) = N * Nat.count P (p - 2) + Nat.count U N + Nat.count W N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [add_mul, one_mul, Nat.count_add, ih, hblock, Nat.count_succ, Nat.count_succ]
    ring

/-- **Density from counts up to multiples of a step.** Let $P$ be a decidable predicate on
$\mathbb N$, let $b>0$ and $a$ be real. If the number of $n<Nb$ with $P(n)$, divided by $N$, tends
to $a$, then the set of $n$ with $P(n)$ has natural density $a/b$.

Source: proved here. -/
public theorem density_of_counts_at_multiples
    (P : ℕ → Prop) [DecidablePred P] (b : ℕ) (hb : 0 < b) (a : ℝ)
    (h : Tendsto (fun N : ℕ => (Nat.count P (N * b) : ℝ) / N) atTop (𝓝 a)) :
    ({n | P n} : Set ℕ).HasDensity (a / b) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hq : Tendsto (fun n : ℕ => n / b) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (k * b)] with n hn
    exact (Nat.le_div_iff_mul_le hb).mpr hn
  have hlo : Tendsto (fun N : ℕ => (Nat.count P (N * b) : ℝ) / ((N + 1 : ℕ) * b))
      atTop (𝓝 (a / b)) := by
    have ht := (h.mul (tendsto_natCast_div_add_atTop (1 : ℝ))).div_const (b : ℝ)
    simp only [mul_one] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    push_cast
    field_simp
  have hhi : Tendsto (fun N : ℕ => (Nat.count P ((N + 1) * b) : ℝ) / (N * b))
      atTop (𝓝 (a / b)) := by
    have hr : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
      have ht := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add (1 : ℝ)
      simp only [add_zero] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
    have ht := ((h.comp (tendsto_add_atTop_nat 1)).mul hr).div_const (b : ℝ)
    simp only [mul_one] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [Function.comp_def]
    push_cast
    field_simp [hnR, hn1]
  have ht : Tendsto (fun n : ℕ => (Nat.count P n : ℝ) / n) atTop (𝓝 (a / b)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.comp hq) (hhi.comp hq)
    · filter_upwards [eventually_ge_atTop b] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (hb.trans_le hn)
      have hbound : n ≤ (n / b + 1) * b := by
        have hdiv := Nat.div_add_mod' n b
        have hmod := Nat.mod_lt n hb
        nlinarith
      have hcount := Nat.count_monotone P (Nat.div_mul_le_self n b)
      exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hcount) hn0
        (by exact_mod_cast hbound)
    · filter_upwards [eventually_ge_atTop b] with n hn
      have hqpos : 0 < n / b := Nat.div_pos hn hb
      have hqR : (0 : ℝ) < ((n / b : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast (Nat.mul_pos hqpos hb)
      have hbound : n ≤ (n / b + 1) * b := by
        have hdiv := Nat.div_add_mod' n b
        have hmod := Nat.mod_lt n hb
        nlinarith
      have hcount := Nat.count_monotone P hbound
      exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hcount) hqR
        (by exact_mod_cast Nat.div_mul_le_self n b)
  exact (density_count_iff P (a / b)).mpr ht

private theorem motzkin_density_formula_proof
    (p : ℕ) (hp : p.Prime)
    (hT : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p])) (hp2 : 2 < p) :
    ({n | generalizedMotzkin 1 1 n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity
        ((((Finset.range (p - 2)).filter
            (fun r => generalizedMotzkin 1 1 r ≡ 0 [ZMOD p])).card : ℝ) /
            (p : ℝ) +
          2 * (((Finset.range (p - 1)).filter (fun m =>
            centralTrinomial 1 1 m ≡
              centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1)
              [ZMOD p])).card : ℝ) /
            (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) +
          2 * (((Finset.range (p - 1)).filter (fun m =>
            centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1)
              [ZMOD p])).card : ℝ) /
            (((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ))) := by
  let : Fact p.Prime := ⟨hp⟩
  let f (n : ℕ) : ZMod p := centralTrinomial 1 1 n
  let t := f (p - 1)
  let A := ((Finset.range (p - 2)).filter
    (fun r => generalizedMotzkin 1 1 r ≡ 0 [ZMOD p])).card
  let B := ((Finset.range (p - 1)).filter (fun m => centralTrinomial 1 1 m ≡
    centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1) [ZMOD p])).card
  let C := ((Finset.range (p - 1)).filter (fun m =>
    centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1) [ZMOD p])).card
  have hv := centralTrinomial_one_one_values
  have hf0 : f 0 = 1 := by
    have h : centralTrinomial 1 1 0 = 1 := by
      simpa using congrArg (fun l : List ℤ => l[0]!) hv
    simp [f, h]
  have hdisc : ¬((1 : ℤ) ^ 2 - 4 * 1 ^ 2 ≡ 0 [ZMOD p]) := by
    have h2 : centralTrinomial 1 1 2 = 3 := by
      simpa using congrArg (fun l : List ℤ => l[2]!) hv
    have hn := hT 2 hp2
    rw [h2, ← ZMod.intCast_eq_intCast_iff] at hn
    simpa [← ZMod.intCast_eq_intCast_iff] using hn
  have hD : (-3 : ZMod p) ≠ 0 := by
    simpa [← ZMod.intCast_eq_intCast_iff] using hdisc
  have hne (n : ℕ) : f n ≠ 0 := by
    simpa only [f, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero] using
      centralTrinomial_mod_prime_ne_zero 1 1 p n hp hT
  have hsq : t * t = 1 := by
    have h := centralTrinomial_prime_minus_one_sq 1 1 p hp hdisc
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one] at h
    simpa only [t, f, pow_two] using h
  have happ (q d : ℕ) (hd : d < p) : f (q * p + d) = f q * f d :=
    centralTrinomial_mul_add_mod p q d hp hd
  have hB : Nat.count (fun n => f (n + 1) = t * f n) (p - 1) = B := by
    rw [Nat.count_eq_card_filter_range]
    dsimp only [B]
    congr 1
    apply Finset.filter_congr
    intro m _
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul]
    change f (m + 1) = t * f m ↔ f m = t * f (m + 1)
    constructor <;> intro h
    · rw [h, ← mul_assoc, hsq, one_mul]
    · rw [h, ← mul_assoc, hsq, one_mul]
  have hC : Nat.count (fun n => f (n + 1) = (1 : ZMod p) * f n) (p - 1) = C := by
    rw [Nat.count_eq_card_filter_range]
    dsimp only [C]
    congr 1
    apply Finset.filter_congr
    intro m _
    rw [← ZMod.intCast_eq_intCast_iff]
    exact (by simpa only [f, one_mul] using (eq_comm : f (m + 1) = f m ↔ f m = f (m + 1)))
  have hmir (k : ℕ) (hk : k < p) : f (p - 1 - k) * (-3 : ZMod p) ^ k = t * f k :=
    trinomial_reflection_scaled p hp hp2 k hk
  have hW := ratio_count_reflection f p hp.one_lt (-3) t t hD (hne (p - 1)) hsq hmir
  have hW1 := ratio_count_reflection f p hp.one_lt (-3) t 1 hD (hne (p - 1))
    (by simp) hmir
  have he : ((-3 : ZMod p) * t) * t = -3 := by rw [mul_assoc, hsq, mul_one]
  have hU := ratio_density f p hp.one_lt hf0 hne happ hsq t
  have hV := ratio_density f p hp.one_lt hf0 hne happ hsq ((-3 : ZMod p) * t)
  have hsqt : t * f (p - 1) = 1 := hsq
  simp only [hsqt, hB, hC] at hU
  simp only [mul_one] at hW1
  have he' : ((-3 : ZMod p) * t) * f (p - 1) = -3 := he
  rw [he', ← hW, hB, ← hW1] at hV
  simp only [hC] at hV
  let d : ℝ := ((p : ℝ) * B + C) / ((p : ℝ) ^ 2 - 1)
  change ({n | f (n + 1) = t * f n} : Set ℕ).HasDensity d at hU
  change ({n | f (n + 1) = (-3 : ZMod p) * t * f n} : Set ℕ).HasDensity d at hV
  have hconst : Tendsto (fun _ : ℕ => (A : ℝ)) atTop (𝓝 (A : ℝ)) := tendsto_const_nhds
  have ht := (hconst.add
    ((density_count_iff (fun n => f (n + 1) = t * f n) d).mp hU)).add
    ((density_count_iff (fun n => f (n + 1) = (-3 : ZMod p) * t * f n) d).mp hV)
  have hlim : Tendsto (fun N : ℕ =>
      (Nat.count (fun n => generalizedMotzkin 1 1 n ≡ 0 [ZMOD p]) (N * p) : ℝ) / N)
      atTop (𝓝 ((A : ℝ) + d + d)) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hcount := motzkin_count_base p hp hp2 hdisc hT happ N
    have hA : Nat.count (fun n => generalizedMotzkin 1 1 n ≡ 0 [ZMOD p]) (p - 2) = A :=
      Nat.count_eq_card_filter_range _ _
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [hcount, hA]
    dsimp only [f, t]
    push_cast
    field_simp [hN0]
  have hd := density_of_counts_at_multiples
    (fun n => generalizedMotzkin 1 1 n ≡ 0 [ZMOD p]) p hp.pos ((A : ℝ) + d + d) hlim
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
  have hm : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have heq : ((A : ℝ) + d + d) / p =
      (A : ℝ) / p + 2 * B / (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) +
        2 * C / (((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ)) := by
    rw [hm]
    dsimp only [d]
    field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0),
      (by linarith : (p : ℝ) + 1 ≠ 0), (by nlinarith : (p : ℝ) ^ 2 - 1 ≠ 0)]
    ring
  rw [heq] at hd
  exact hd

private theorem motzkin_digit_count_witnesses
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hT : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p])) :
    (∃ m < p - 1, centralTrinomial 1 1 m ≡
      centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1) [ZMOD p]) ∧
    (∃ m < p - 1, centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1) [ZMOD p]) := by
  let : Fact p.Prime := ⟨hp⟩
  have hv := centralTrinomial_one_one_values
  have h0 : centralTrinomial 1 1 0 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[0]!) hv
  have h1 : centralTrinomial 1 1 1 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[1]!) hv
  have h2 : centralTrinomial 1 1 2 = 3 := by
    simpa using congrArg (fun l : List ℤ => l[2]!) hv
  have hdisc : ¬((1 : ℤ) ^ 2 - 4 * 1 ^ 2 ≡ 0 [ZMOD p]) := by
    have hn := hT 2 hp2
    rw [h2, ← ZMod.intCast_eq_intCast_iff] at hn
    simpa [← ZMod.intCast_eq_intCast_iff] using hn
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact hT 2 (by decide) (by rw [h2]; decide)
  have hp5 : 5 ≤ p := by
    by_contra h
    have hp4 : p = 4 := by omega
    subst p
    exact absurd hp (by decide)
  have hs := centralTrinomial_prime_minus_one_sq 1 1 p hp hdisc
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one] at hs
  have ht := mul_self_eq_one_iff.mp (show
    (centralTrinomial 1 1 (p - 1) : ZMod p) * centralTrinomial 1 1 (p - 1) = 1 by
      simpa [pow_two] using hs)
  constructor
  · rcases ht with ht | ht
    · refine ⟨0, by omega, ?_⟩
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, h0, zero_add, h1, ht]
      simp
    · refine ⟨p - 3, by omega, ?_⟩
      have hs1 := centralTrinomial_mod_prime_symmetry 1 1 p 1 hp hp2 (by omega)
      have hs2 := centralTrinomial_mod_prime_symmetry 1 1 p 2 hp hp2 (by omega)
      have hi1 : p - 1 - 1 = p - 2 := by omega
      have hi2 : p - 1 - 2 = p - 3 := by omega
      rw [hi1, h1, ← ZMod.intCast_eq_intCast_iff] at hs1
      rw [hi2, h2, ← ZMod.intCast_eq_intCast_iff] at hs2
      norm_num at hs1 hs2
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, ht,
        show p - 3 + 1 = p - 2 by omega, hs1, hs2,
        show (p - 1) / 2 - 1 = ((p - 1) / 2 - 2) + 1 by omega, pow_succ]
      ring
  · refine ⟨0, by omega, ?_⟩
    rw [zero_add, h0, h1]

/-- **Zero density of Motzkin numbers modulo a prime.** Let $p$ be a prime, and write
$M_n = M^{(1,1)}_n$ for the Motzkin numbers and $T_r = T^{(1,1)}_r$ for the central trinomial
coefficients. If $T_r \equiv 0 \pmod p$ for some $r < p$, then the set of $n \in \mathbb{N}$ with
$M_n \equiv 0 \pmod p$ has natural density $1$. If instead $T_r \not\equiv 0 \pmod p$ for every
$r < p$ and $p > 2$, let $A$ be the number of $r < p - 2$ with $M_r \equiv 0 \pmod p$, let $B$ be
the number of $m < p - 1$ with $T_m \equiv T_{p-1} T_{m+1} \pmod p$, and let $C$ be the number of
$m < p - 1$ with $T_m \equiv T_{m+1} \pmod p$; then this set has natural density
$$D_0 = \frac{A}{p} + \frac{2B}{(p-1)(p+1)} + \frac{2C}{(p-1)p(p+1)},$$
and $D_0 \ge \frac{2}{p(p-1)}$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Corollary 4. The paper's conjecture-conditional middle clause is
omitted. -/
public theorem motzkin_zero_density
    (p : ℕ) (hp : p.Prime) :
    ((∃ r < p, centralTrinomial 1 1 r ≡ 0 [ZMOD p]) →
      ({n | generalizedMotzkin 1 1 n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1) ∧
    ((∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p])) → 2 < p →
      let D₀ :=
        ((((Finset.range (p - 2)).filter
            (fun r => generalizedMotzkin 1 1 r ≡ 0 [ZMOD p])).card : ℝ) /
            (p : ℝ) +
          2 * (((Finset.range (p - 1)).filter (fun m =>
            centralTrinomial 1 1 m ≡
              centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1)
              [ZMOD p])).card : ℝ) /
            (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) +
          2 * (((Finset.range (p - 1)).filter (fun m =>
            centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1)
              [ZMOD p])).card : ℝ) /
            (((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ)))
      ({n | generalizedMotzkin 1 1 n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity D₀ ∧
        2 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤ D₀)
    := by
  constructor
  · intro hzero
    exact motzkin_density_one_proof p hp hzero
  · intro hT hp2 D₀
    constructor
    · exact motzkin_density_formula_proof p hp hT hp2
    · obtain ⟨hB, hC⟩ := motzkin_digit_count_witnesses p hp hp2 hT
      have hb : 1 ≤ ((Finset.range (p - 1)).filter (fun m =>
          centralTrinomial 1 1 m ≡
            centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1) [ZMOD p])).card := by
        obtain ⟨m, hm, hz⟩ := hB
        exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hz⟩⟩
      have hc : 1 ≤ ((Finset.range (p - 1)).filter (fun m =>
          centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1) [ZMOD p])).card := by
        obtain ⟨m, hm, hz⟩ := hC
        exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hz⟩⟩
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hm0 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < p - 1 by omega)
      have hb' : (1 : ℝ) ≤ ((Finset.range (p - 1)).filter (fun m =>
          centralTrinomial 1 1 m ≡
            centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1) [ZMOD p])).card := by
        exact_mod_cast hb
      have hc' : (1 : ℝ) ≤ ((Finset.range (p - 1)).filter (fun m =>
          centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1) [ZMOD p])).card := by
        exact_mod_cast hc
      have hm : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      dsimp only [D₀]
      have hA : (0 : ℝ) ≤ ((Finset.range (p - 2)).filter
          (fun r => generalizedMotzkin 1 1 r ≡ 0 [ZMOD p])).card := Nat.cast_nonneg _
      have hbterm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb' (show (0 : ℝ) ≤ 2 by norm_num))
        (show (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ) by positivity)
      have hcterm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc' (show (0 : ℝ) ≤ 2 by norm_num))
        (show (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ) by positivity)
      have heq : 2 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) =
          2 / (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) +
          2 / (((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ)) := by
        rw [hm]
        field_simp [hp0.ne', (by linarith : (p : ℝ) - 1 ≠ 0), (by positivity : (p : ℝ) + 1 ≠ 0)]
      rw [heq]
      linarith [div_nonneg hA hp0.le]

end MetaMathlibExt
