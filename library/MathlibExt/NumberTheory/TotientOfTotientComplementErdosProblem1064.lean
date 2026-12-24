/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.NumberTheory.TotientOfTotientComplement
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree
import MathlibExt.NumberTheory.PrimeCounting.DirichletDensityArithmeticProgression

/-!
# Comparing the totient with the totient of its complement

* `totientExceedsAlmostAll_holds` proves the density-one assertion of Erdős Problem 1064.

Source: T. F. Bloom, Erdős Problems, Problem #1064, https://www.erdosproblems.com/1064 (status
PROVED). UnsolvedMath record UM-30007150 (`EP-1064`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

"Almost all" is natural density `1`, written as the proportion of `n < N` tending to `1`. `n - φ(n)`
is truncated subtraction, harmless since `φ(n) ≤ n`. Only the density-one claim is proved here.
Compared with the formal-conjectures statement `ErdosProblems/1064.lean` (equivalent; no code
imported).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientOfTotientComplementErdosProblem1064Wanted

/-- The proportion of `n < N` with `φ(n - φ(n)) < φ(n)`. -/
noncomputable def totientExceedsProportion (N : ℕ) : ℝ :=
  (((Finset.range N).filter fun n => Nat.totient (n - Nat.totient n) < Nat.totient n).card : ℝ) / N

/-- Erdős Problem 1064, first part: `φ(n) > φ(n - φ(n))` for almost all `n` (natural density `1`).
-/
def totientExceedsAlmostAll : Prop :=
  Filter.Tendsto totientExceedsProportion Filter.atTop (nhds 1)

section Helpers

open Finset Filter Topology
open MetaMathlibExt.NumberTheory.PrimeCounting

private noncomputable def totientFactor (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹

private lemma totientFactor_pos {p : ℕ} (hp : p.Prime) : 0 < totientFactor p := by
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

private lemma totientFactor_le_one (p : ℕ) : totientFactor p ≤ 1 :=
  sub_le_self _ (by positivity)

private lemma totient_real (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, totientFactor p := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

private lemma totient_split (n K : ℕ) :
    (n.totient : ℝ) = (n : ℝ) * (∏ p ∈ n.primeFactors.filter (· ≤ K), totientFactor p) *
      ∏ p ∈ n.primeFactors.filter (K < ·), totientFactor p := by
  rw [totient_real, mul_assoc, ← prod_filter_mul_prod_filter_not n.primeFactors (· ≤ K)]
  simp only [not_le]

private noncomputable def primeTail (K n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (K < ·), (p : ℝ)⁻¹

private lemma one_sub_sum_inv_le_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    1 - ∑ p ∈ s, (p : ℝ)⁻¹ ≤ ∏ p ∈ s, totientFactor p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp' := totientFactor_pos (hs p (mem_insert_self p s))
    have h := ih fun q hq => hs q (mem_insert_of_mem hq)
    simp only [sum_insert hp, prod_insert hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left h hp'.le)
    have hsum : 0 ≤ ∑ q ∈ s, (q : ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
    have hinv : 0 ≤ (p : ℝ)⁻¹ := by positivity
    dsimp [totientFactor]
    nlinarith [mul_nonneg hinv hsum]

private lemma exists_totient_lower_bound (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, primeTail K n ≤ 1 / 2 → c * n ≤ n.totient := by
  let s := (range (K + 1)).filter Nat.Prime
  refine ⟨(∏ p ∈ s, totientFactor p) / 2, ?_, fun n hn => ?_⟩
  · exact div_pos (prod_pos fun p hp => totientFactor_pos (mem_filter.mp hp).2) (by norm_num)
  have hsmall : ∏ p ∈ s, totientFactor p ≤
      ∏ p ∈ n.primeFactors.filter (· ≤ K), totientFactor p := by
    apply prod_le_prod_of_subset_of_le_one₀
    · intro p hp
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₂),
        Nat.prime_of_mem_primeFactors h₁⟩
    · exact fun p hp => (totientFactor_pos (mem_filter.mp hp).2).le
    · exact fun p _ _ => totientFactor_le_one p
  have hlarge : (1 / 2 : ℝ) ≤ ∏ p ∈ n.primeFactors.filter (K < ·), totientFactor p := by
    refine le_trans ?_ (one_sub_sum_inv_le_prod _ fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    dsimp [primeTail] at hn
    linarith
  rw [totient_split n K]
  calc
    _ = (n : ℝ) * (∏ p ∈ s, totientFactor p) * (1 / 2) := by ring
    _ ≤ _ := by
      gcongr
      exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun p hp =>
        (totientFactor_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).le)

private lemma comparison_of_small_prime_dvd {n K : ℕ} {c : ℝ}
    (hn : 0 < n) (hφ : c * n ≤ n.totient) (htail : primeTail K n < c)
    (hdvd : K.factorial ∣ n.totient) :
    (n - n.totient).totient < n.totient := by
  -- Every small prime divisor of n also divides the complement.
  let m := n - n.totient
  by_cases hm : m = 0
  · simpa [m, hm] using Nat.totient_pos.mpr hn
  let s := n.primeFactors.filter (· ≤ K)
  have hs : s ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
    obtain ⟨hprime, hpn, _⟩ := Nat.mem_primeFactors.mp h₁
    have hpφ := (Nat.dvd_factorial hprime.pos h₂).trans hdvd
    exact Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_sub hpn hpφ, hm⟩
  have hsmall := prod_le_prod_of_subset_of_le_one₀ (f := totientFactor) hs
    (fun p hp => (totientFactor_pos (Nat.prime_of_mem_primeFactors hp)).le)
    (fun p _ _ => totientFactor_le_one p)
  have hlarge := one_sub_sum_inv_le_prod (n.primeFactors.filter (K < ·))
    (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
  change 1 - primeTail K n ≤ _ at hlarge
  have hmreal : (m : ℝ) = n - (n.totient : ℝ) := Nat.cast_sub (Nat.totient_le _)
  have hmn : (m : ℝ) < n * ∏ p ∈ n.primeFactors.filter (K < ·), totientFactor p := by
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlt : 1 - c < ∏ p ∈ n.primeFactors.filter (K < ·), totientFactor p := by linarith
    linarith [mul_lt_mul_of_pos_left hlt hpos]
  have hspos : 0 < ∏ p ∈ s, totientFactor p :=
    prod_pos fun p hp => totientFactor_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
  change m.totient < n.totient
  suffices (m.totient : ℝ) < (n.totient : ℝ) by exact_mod_cast this
  calc
    (m.totient : ℝ) ≤ m * ∏ p ∈ s, totientFactor p := by
      rw [totient_real]
      exact mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)
    _ < (n : ℝ) * (∏ p ∈ n.primeFactors.filter (K < ·), totientFactor p) *
        ∏ p ∈ s, totientFactor p := mul_lt_mul_of_pos_right hmn hspos
    _ = n.totient := by rw [totient_split n K]; dsimp [s]; ring

private lemma sum_primeTail_le (K N : ℕ) :
    ∑ n ∈ Ioc 0 N, primeTail K n ≤ (∑ p ∈ Ioc K N, 1 / (p : ℝ) ^ 2) * N := by
  calc
    _ = ∑ p ∈ (Ioc K N).filter Nat.Prime,
        ∑ _n ∈ (Ioc 0 N).filter (p ∣ ·), (p : ℝ)⁻¹ := by
      unfold primeTail
      apply sum_comm'
      intro n p
      simp only [mem_Ioc, mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hn, hN⟩, ⟨hp, hd, _⟩, hK⟩
        exact ⟨⟨⟨hn, hN⟩, hd⟩, ⟨hK, (Nat.le_of_dvd hn hd).trans hN⟩, hp⟩
      · rintro ⟨⟨⟨hn, hN⟩, hd⟩, ⟨hK, _⟩, hp⟩
        exact ⟨⟨hn, hN⟩, ⟨hp, hd, hn.ne'⟩, hK⟩
    _ ≤ ∑ p ∈ (Ioc K N).filter Nat.Prime, 1 / (p : ℝ) ^ 2 * N := by
      apply sum_le_sum
      intro p _
      rw [sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
      calc
        _ ≤ ((N : ℝ) / p) * (p : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

private lemma exists_small_tail_count {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ N : ℕ,
      (((Ioc 0 N).filter (fun n => t ≤ primeTail K n)).card : ℝ) ≤ δ * N := by
  classical
  obtain ⟨u, hu⟩ := summable_iff_vanishing_norm.mp
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)) (δ * t) (mul_pos hδ ht)
  refine ⟨u.sup id, fun N => ?_⟩
  let bad := (Ioc 0 N).filter (fun n => t ≤ primeTail (u.sup id) n)
  have hdisj : Disjoint (Ioc (u.sup id) N) u :=
    disjoint_left.mpr fun _ hp hpu => (mem_Ioc.mp hp).1.not_ge (le_sup (f := id) hpu)
  have hsum := hu _ hdisj
  rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => by positivity)] at hsum
  change (bad.card : ℝ) ≤ δ * N
  calc
    (bad.card : ℝ) ≤ (∑ n ∈ Ioc 0 N, primeTail (u.sup id) n) / t := by
      apply (le_div_iff₀ ht).mpr
      calc
        (bad.card : ℝ) * t = ∑ _n ∈ bad, t := by simp
        _ ≤ ∑ n ∈ bad, primeTail (u.sup id) n := sum_le_sum fun _ hn => (mem_filter.mp hn).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => by
          unfold primeTail
          exact sum_nonneg fun _ _ => by positivity
    _ ≤ ((δ * t) * N) / t :=
      div_le_div_of_nonneg_right
        ((sum_primeTail_le _ _).trans (mul_le_mul_of_nonneg_right hsum.le (Nat.cast_nonneg _)))
        ht.le
    _ = δ * N := by field_simp

private lemma prime_rpow_tendsto :
    Tendsto (fun x : ℝ => ∑' p : {p : ℕ // p.Prime}, (p.val : ℝ) ^ (-x))
      (𝓝[>] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun x : ℝ => x - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using ((continuous_sub_right (1 : ℝ)).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x hx => sub_pos.mpr hx
  have hlog := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)
  obtain ⟨C, _, hC⟩ := prime_sums_near_one.1.exists_nonneg
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [tendsto_atTop.mp hlog (B + C), hC.bound] with x hx hbound
  simp only [Function.comp_apply] at hx
  rw [norm_one, mul_one, Real.norm_eq_abs, one_div, Real.log_inv, abs_le] at hbound
  linarith [hbound.1]

private lemma not_summable_primes_one_mod {d : ℕ} (hd : 0 < d) :
    ¬ Summable (fun p : {p : ℕ // p.Prime ∧ p ≡ 1 [MOD d]} => (p.val : ℝ)⁻¹) := by
  intro h
  let S : ℝ := ∑' p : {p : ℕ // p.Prime ∧ p ≡ 1 [MOD d]}, (p.val : ℝ)⁻¹
  let c : ℝ := 1 / (d.totient : ℝ)
  have hc : 0 < c := one_div_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hd)
  have hratio := dirichlet_density_primes_arithmetic_progression 1 d hd (Nat.coprime_one_left d)
  have hnear := hratio.eventually_const_lt (show c / 2 < c by linarith)
  have hlarge := tendsto_atTop.mp prime_rpow_tendsto (max 1 ((S + 1) / (c / 2)))
  have he : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), False := by
    filter_upwards [hnear, hlarge, eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)]
      with x hx hB hx1
    let A : ℝ := ∑' p : {p : ℕ // p.Prime ∧ p ≡ 1 [MOD d]}, (p.val : ℝ) ^ (-x)
    let B : ℝ := ∑' p : {p : ℕ // p.Prime}, (p.val : ℝ) ^ (-x)
    change c / 2 < A / B at hx
    change max 1 ((S + 1) / (c / 2)) ≤ B at hB
    have hBpos : 0 < B := zero_lt_one.trans_le ((le_max_left _ _).trans hB)
    have hs : A ≤ S := by
      apply Summable.tsum_le_tsum _ _ h
      · intro p
        have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.1.one_le
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hp (by linarith [Set.mem_Ioi.mp hx1])
      · exact (Real.summable_nat_rpow.mpr (by linarith [Set.mem_Ioi.mp hx1])).subtype _
    have hb := (div_le_iff₀ (half_pos hc)).mp ((le_max_right _ _).trans hB)
    linarith [(lt_div_iff₀ hBpos).mp hx]
  exact he.exists.elim fun _ hfalse => hfalse

private lemma exists_small_coprime_ratio {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℕ, 0 < Q ∧ (Q.totient : ℝ) / Q < δ ∧
      ∀ n, ¬ d ∣ n.totient → Q.Coprime n := by
  classical
  have hex : ∃ s : Finset {p : ℕ // p.Prime ∧ p ≡ 1 [MOD d]},
      -Real.log δ < ∑ p ∈ s, (p.val : ℝ)⁻¹ := by
    by_contra! h
    exact not_summable_primes_one_mod hd (summable_of_sum_le (fun _ => by positivity) h)
  obtain ⟨s, hs⟩ := hex
  let u := s.image Subtype.val
  have hu : ∀ p ∈ u, p.Prime ∧ p ≡ 1 [MOD d] := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact q.property
  let Q := ∏ p ∈ u, p
  have hQ : 0 < Q := prod_pos fun p hp => (hu p hp).1.pos
  refine ⟨Q, hQ, ?_, fun n hn => ?_⟩
  · have hsum : -Real.log δ < ∑ p ∈ u, (p : ℝ)⁻¹ := by
      simpa only [u, sum_image Subtype.val_injective.injOn] using hs
    have hfac : Q.primeFactors = u := Nat.primeFactors_prod fun p hp => (hu p hp).1
    rw [totient_real, hfac, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hQ.ne')]
    calc
      ∏ p ∈ u, totientFactor p ≤ ∏ p ∈ u, Real.exp (-(p : ℝ)⁻¹) := by
        apply prod_le_prod₀
        · exact fun p hp => (totientFactor_pos (hu p hp).1).le
        · intro p _
          simpa [totientFactor, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p : ℝ)⁻¹)
      _ = Real.exp (-(∑ p ∈ u, (p : ℝ)⁻¹)) := by rw [← sum_neg_distrib, Real.exp_sum]
      _ < δ := by
        rw [← Real.exp_log hδ]
        exact Real.exp_lt_exp.mpr (by linarith)
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨hp', hmod⟩ := hu p hp
    rw [hp'.coprime_iff_not_dvd]
    intro hpn
    apply hn
    have hdp : d ∣ p - 1 := (Nat.modEq_iff_dvd' hp'.one_le).mp hmod.symm
    rw [← Nat.totient_prime hp'] at hdp
    exact hdp.trans (Nat.totient_dvd_of_dvd hpn)

private lemma eventually_small_nondivisibility_count {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      (((range N).filter (fun n => ¬ d ∣ n.totient)).card : ℝ) ≤ δ * N := by
  obtain ⟨Q, hQ, hratio, hcop⟩ := exists_small_coprime_ratio hd (half_pos hδ)
  filter_upwards [eventually_ge_atTop Q] with N hN
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNr : (Q : ℝ) ≤ N := by exact_mod_cast hN
  have hNr' : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hcard : ((range N).filter (fun n => ¬ d ∣ n.totient)).card ≤
      Q.totient * (N / Q + 1) := by
    have hsubset :
        (range N).filter (fun n => ¬ d ∣ n.totient) ⊆ (range N).filter (Q.Coprime ·) := by
      intro n hn
      obtain ⟨hnN, hnd⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hnN, hcop n hnd⟩
    exact (card_le_card hsubset).trans (by simpa using Nat.Ico_filter_coprime_le 0 N hQ.ne')
  have hbound : ((N / Q : ℕ) : ℝ) + 1 ≤ 2 * ((N : ℝ) / Q) := by
    linarith [Nat.cast_div_le (α := ℝ) (m := N) (n := Q), (one_le_div hQr).mpr hNr]
  have hφ := (lt_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp hratio
  calc
    _ ≤ ((Q.totient * (N / Q + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (Q.totient : ℝ) * (2 * ((N : ℝ) / Q)) := by push_cast; gcongr
    _ = (2 * ((Q.totient : ℝ) / Q)) * N := by ring
    _ ≤ δ * N := mul_le_mul_of_nonneg_right hφ.le hNr'

private lemma tendsto_proportion : totientExceedsAlmostAll := by
  classical
  unfold totientExceedsAlmostAll
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun N => ?_⟩
  · let δ := (1 - a) / 5
    have hδ : 0 < δ := by dsimp [δ]; linarith
    -- First bound the totient ratio below, then make the tail smaller than that bound.
    obtain ⟨L, hL⟩ := exists_small_tail_count (by norm_num : (0 : ℝ) < 1 / 2) hδ
    obtain ⟨c, hc, hlower⟩ := exists_totient_lower_bound L
    obtain ⟨K, hK⟩ := exists_small_tail_count hc hδ
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    filter_upwards [eventually_ge_atTop M,
      eventually_small_nondivisibility_count (Nat.factorial_pos K) hδ] with N hN hdvd
    have hδN : 1 < δ * (N : ℝ) := by
      have hMN : (M : ℝ) ≤ N := by exact_mod_cast hN
      linarith [(div_lt_iff₀ hδ).mp (hM.trans_le hMN)]
    have hNpos : (0 : ℝ) < N := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le h]
    let good (n : ℕ) := (n - n.totient).totient < n.totient
    let bad := (range N).filter (fun n => ¬ good n)
    let lo := (Ioc 0 N).filter (fun n => 1 / 2 ≤ primeTail L n)
    let hi := (Ioc 0 N).filter (fun n => c ≤ primeTail K n)
    let nd := (range N).filter (fun n => ¬ K.factorial ∣ n.totient)
    have hincl : bad ⊆ insert 0 ((lo ∪ hi) ∪ nd) := by
      intro n hn
      obtain ⟨hnN, hbad⟩ := mem_filter.mp hn
      by_cases hn0 : n = 0
      · simp [hn0]
      have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hnI : n ∈ Ioc 0 N := mem_Ioc.mpr ⟨hpos, (mem_range.mp hnN).le⟩
      by_cases hlow : 1 / 2 ≤ primeTail L n
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hnI, hlow⟩)))
      by_cases hhigh : c ≤ primeTail K n
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hnI, hhigh⟩)))
      by_cases hdiv : K.factorial ∣ n.totient
      · exact (hbad (comparison_of_small_prime_dvd hpos
          (hlower n (lt_of_not_ge hlow).le) (lt_of_not_ge hhigh) hdiv)).elim
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hnN, hdiv⟩))
    have hcard : bad.card ≤ lo.card + hi.card + nd.card + 1 := calc
      _ ≤ (insert 0 ((lo ∪ hi) ∪ nd)).card := card_le_card hincl
      _ ≤ (lo ∪ hi ∪ nd).card + 1 := card_insert_le ..
      _ ≤ _ := by linarith [card_union_le (lo ∪ hi) nd, card_union_le lo hi]
    have hc' : (bad.card : ℝ) ≤ (lo.card : ℝ) + hi.card + nd.card + 1 := by exact_mod_cast hcard
    have heq : (((range N).filter good).card : ℝ) + bad.card = N := by
      have h := card_filter_add_card_filter_not (s := range N) good
      exact_mod_cast h.trans (card_range N)
    change a < (((range N).filter good).card : ℝ) / N
    apply (lt_div_iff₀ hNpos).mpr
    have hgap : (5 * δ) * (N : ℝ) = (1 - a) * N := by dsimp [δ]; ring
    linarith [hL N, hK N, hdvd]
  · have hle : totientExceedsProportion N ≤ 1 := by
      unfold totientExceedsProportion
      apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_range N)
    exact hle.trans_lt ha

end Helpers

/--
Resolved true: Luca and Pomerance proved that `φ(n) > φ(n - φ(n))` holds on a set of natural density
`1` (indeed `φ(n) > φ(n - φ(n)) + f(n)` for almost all `n` whenever `f(n) = o(n)`);
erdosproblems.com/1064 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#1064, https://www.erdosproblems.com/1064 (status PROVED); resolution: F. Luca and C. Pomerance, On
some problems of Mąkowski-Schinzel and Erdős concerning the arithmetical functions φ and σ, Colloq.
Math. (2002), 111-130; A. Grytczuk, F. Luca and M. Wójtowicz, A conjecture of Erdős concerning
inequalities for the Euler totient function, Publ. Math. Debrecen (2001), 9-16, Luca-Pomerance: φ(n)
> φ(n - φ(n)) has density 1; Grytczuk-Luca-Wójtowicz: φ(n) < φ(n - φ(n)) infinitely often, e.g. n =
15 · 2^k (erdosproblems.com/1064), https://www.erdosproblems.com/1064.
-/
public theorem totientExceedsAlmostAll_holds : totientExceedsAlmostAll
    := by
  exact tendsto_proportion


end MathlibExt.NumberTheory.TotientOfTotientComplementErdosProblem1064Wanted
