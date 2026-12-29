/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DivisorInDyadicInterval.Basic
import MathlibExt.NumberTheory.DivisorInDyadicInterval.Estimates
import MathlibExt.NumberTheory.DivisorInDyadicInterval.Upper
import MathlibExt.Data.Finset.PeriodicCount
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Integers with a divisor in `(n, 2n)`: the growth of their density

The density `δ(n)` of the integers with a divisor in `(n, 2n)` exists and
`δ(n) ≍ (log n)^{-α} (log log n)^{-3/2}` with `α = 1 - (1 + log log 2)/log 2`.
-/

namespace MathlibExt.NumberTheory.DivisorInDyadicInterval

open Finset Filter Asymptotics
open scoped Topology
open DivisorInDyadicIntervalErdosProblem446Wanted

/- `ℒ°(a)`: the `σ` such that `a` has a divisor in the open interval `(e^σ, 2e^σ)`. -/
noncomputable def fordSetOpen (a : ℕ) : Set ℝ :=
  ⋃ d ∈ a.divisors, Set.Ioo (Real.log d - Real.log 2) (Real.log d)

theorem fordSetOpen_subset (a : ℕ) : fordSetOpen a ⊆ fordSet a :=
  Set.biUnion_mono le_rfl fun _ _ ↦ Set.Ioo_subset_Ico_self

/- `ℒ°(a)` and `ℒ(a)` differ by finitely many points. -/
theorem volume_fordSetOpen (a : ℕ) :
    MeasureTheory.volume (fordSetOpen a) = MeasureTheory.volume (fordSet a) := by
  classical
  set S : Set ℝ := (a.divisors.image (fun d : ℕ ↦ Real.log d - Real.log 2) : Set ℝ) with hS
  have hS0 : MeasureTheory.volume S = 0 := (Finset.finite_toSet _).measure_zero _
  have hsub : fordSet a ⊆ fordSetOpen a ∪ S := by
    intro σ hσ
    simp only [fordSet, Set.mem_iUnion, Set.mem_Ico] at hσ
    obtain ⟨d, hd, h1, h2⟩ := hσ
    rcases eq_or_lt_of_le h1 with h | h
    · right
      rw [hS, Finset.coe_image]
      exact ⟨d, hd, h⟩
    · left
      simp only [fordSetOpen, Set.mem_iUnion, Set.mem_Ioo]
      exact ⟨d, hd, h, h2⟩
  refine le_antisymm (MeasureTheory.measure_mono (fordSetOpen_subset a)) ?_
  calc MeasureTheory.volume (fordSet a) ≤ MeasureTheory.volume (fordSetOpen a ∪ S) :=
        MeasureTheory.measure_mono hsub
    _ ≤ MeasureTheory.volume (fordSetOpen a) + MeasureTheory.volume S :=
        MeasureTheory.measure_union_le _ _
    _ = MeasureTheory.volume (fordSetOpen a) := by rw [hS0, add_zero]

theorem card_coprime_ge (P X : ℕ) (hP : 0 < P) :
    (X : ℝ) * ((P.totient : ℝ) / P) - P.totient ≤
      (((range X).filter (Nat.Coprime P)).card : ℝ) := by
  have hX : X / P * P ≤ X := Nat.div_mul_le_self X P
  have h1 : ((range (X / P * P)).filter (Nat.Coprime P)).card ≤
      ((range X).filter (Nat.Coprime P)).card :=
    card_le_card (filter_subset_filter _ (range_subset_range.mpr hX))
  rw [Finset.card_filter_periodic P (X / P) hP _ (fun x ↦ by
    rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm P (x % P), ← Nat.gcd_rec])] at h1
  have h2 : ((range P).filter (Nat.Coprime P)).card = P.totient := rfl
  rw [h2] at h1
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h3 : (X : ℝ) / P - 1 ≤ ((X / P : ℕ) : ℝ) := by
    have h4 : X < (X / P + 1) * P := by
      have := Nat.lt_div_mul_add (a := X) hP
      rw [add_mul, one_mul]; omega
    have h5 : (X : ℝ) < ((X / P : ℕ) + 1) * P := by exact_mod_cast h4
    rw [div_sub_one hP'.ne', div_le_iff₀ hP']
    linarith
  have h6 : ((X / P : ℕ) : ℝ) * P.totient ≤
      (((range X).filter (Nat.Coprime P)).card : ℝ) := by
    exact_mod_cast h1
  have h7 : ((X : ℝ) / P - 1) * P.totient ≤ ((X / P : ℕ) : ℝ) * P.totient :=
    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
  calc (X : ℝ) * ((P.totient : ℝ) / P) - P.totient = ((X : ℝ) / P - 1) * P.totient := by ring
    _ ≤ _ := h7.trans h6

theorem eq_two_of_primorialBelow_eq_one {p : ℕ} (hp : p.Prime) (h : primorialBelow p = 1) :
    p = 2 := by
  by_contra hne
  have h3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hne)
  have : 2 ∣ primorialBelow p :=
    Finset.dvd_prod_of_mem _ (Nat.mem_primesBelow.mpr ⟨h3, Nat.prime_two⟩)
  rw [h] at this
  omega

theorem eq_one_of_mem_smoothNumbers_two {a : ℕ} (ha : a ∈ Nat.smoothNumbers 2) : a = 1 := by
  rw [Nat.mem_smoothNumbers'] at ha
  by_contra hne
  have h0 : a ≠ 0 := by
    rintro rfl
    exact absurd (ha 2 Nat.prime_two (dvd_zero 2)) (lt_irrefl 2)
  obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd hne
  exact absurd (ha q hq hqa) (not_lt.mpr hq.two_le)

/- The decomposition `m = a p r` (`a` `z`-smooth, `p > z` prime, `r` free of primes below `p`)
is unique. -/
theorem eq_of_mul_prime_mul {z a a' p p' r r' : ℕ} (ha : a ∈ Nat.smoothNumbers (z + 1))
    (ha' : a' ∈ Nat.smoothNumbers (z + 1)) (hp : p.Prime) (hp' : p'.Prime) (hzp : z < p)
    (hzp' : z < p') (hr : Nat.Coprime (primorialBelow p) r)
    (hr' : Nat.Coprime (primorialBelow p') r') (h : a * p * r = a' * p' * r') :
    a = a' ∧ p = p' := by
  have ha0 := Nat.ne_zero_of_mem_smoothNumbers ha
  have ha0' := Nat.ne_zero_of_mem_smoothNumbers ha'
  by_cases hr0 : r = 0
  · have hr0' : r' = 0 := by
      rw [hr0, mul_zero] at h
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 ha0'
        · exact absurd h2 hp'.ne_zero
      · exact h1
    rw [hr0, Nat.coprime_zero_right] at hr
    rw [hr0', Nat.coprime_zero_right] at hr'
    have hp2 := eq_two_of_primorialBelow_eq_one hp hr
    have hp2' := eq_two_of_primorialBelow_eq_one hp' hr'
    have hz : z + 1 ≤ 2 := by omega
    have h1 := eq_one_of_mem_smoothNumbers_two (Nat.smoothNumbers_mono hz ha)
    have h2 := eq_one_of_mem_smoothNumbers_two (Nat.smoothNumbers_mono hz ha')
    exact ⟨h1.trans h2.symm, hp2.trans hp2'.symm⟩
  · have hrough := coprime_primorialBelow_iff.mp hr
    have hrough' := coprime_primorialBelow_iff.mp hr'
    have hsm := Nat.mem_smoothNumbers'.mp ha
    have hsm' := Nat.mem_smoothNumbers'.mp ha'
    have key : ∀ {p p' a' r' : ℕ}, p.Prime → p'.Prime → z < p → a' ∈ Nat.smoothNumbers (z + 1) →
        (∀ q, q.Prime → q ∣ r' → p' ≤ q) → p ∣ a' * p' * r' → p' ≤ p := by
      intro p p' a' r' hp hp' hzp ha' hr' hdvd
      rcases (Nat.Prime.dvd_mul hp).mp hdvd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
        · exact absurd ((Nat.mem_smoothNumbers'.mp ha') p hp h2) (by omega)
        · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hp hp').mp h2).symm
      · exact hr' p hp h1
    have hd1 : p ∣ a' * p' * r' := by rw [← h]; exact Dvd.intro (a * r) (by ring)
    have hd2 : p' ∣ a * p * r := by rw [h]; exact Dvd.intro (a' * r') (by ring)
    have h1 : p' ≤ p := key hp hp' hzp ha' hrough' hd1
    have h2 : p ≤ p' := key hp' hp hzp' ha hrough hd2
    have hpp : p = p' := le_antisymm h2 h1
    subst hpp
    have h3 : a * r = a' * r' := by
      have : a * r * p = a' * r' * p := by linarith [h]
      exact Nat.eq_of_mul_eq_mul_right hp.pos this
    have hsub : Nat.smoothNumbers (z + 1) ⊆ Nat.smoothNumbers p := Nat.smoothNumbers_mono hzp
    have hd3 : a ∣ a' * r' := by rw [← h3]; exact Dvd.intro r rfl
    have hd4 : a' ∣ a * r := by rw [h3]; exact Dvd.intro r' rfl
    have hd1 : a ∣ a' := dvd_of_smooth_dvd_mul (hsub ha) hrough' hd3
    have hd2 : a' ∣ a := dvd_of_smooth_dvd_mul (hsub ha') hrough hd4
    exact ⟨Nat.dvd_antisymm hd1 hd2, rfl⟩

open scoped Classical in
/- **Lower bound through a unique decomposition.** Write `m = a p r` with `a` the `z`-smooth part
of `m` and `p` the least prime factor of `m` above `z`; the events for distinct `(a, p)` are
disjoint, have density `∏_{q<p}(1-1/q)/(a p)`, and lie in `withDivisorIn n` when
`log n - log p ∈ ℒ°(a)`. -/
theorem tsum_le_dyadicDensity (n z : ℕ) :
    ∑' a : Nat.smoothNumbers (z + 1), ((a : ℕ) : ℝ)⁻¹ *
      ∑ p ∈ (Finset.Ioc z (2 * n)).filter Nat.Prime,
        (if Real.log n - Real.log p ∈ fordSetOpen a then primeProdBelow p * (p : ℝ)⁻¹ else 0) ≤
      dyadicDensity n := by
  classical
  refine tsum_le_of_sum_le' (dyadicDensity_nonneg n) fun F ↦ ?_
  set Pz := (Finset.Ioc z (2 * n)).filter Nat.Prime with hPz
  set G := (F ×ˢ Pz).filter
    (fun x : Nat.smoothNumbers (z + 1) × ℕ ↦ Real.log n - Real.log x.2 ∈ fordSetOpen x.1) with hG
  set c : Nat.smoothNumbers (z + 1) × ℕ → ℝ := fun x ↦
    primeProdBelow x.2 * ((x.2 : ℝ))⁻¹ * (((x.1 : ℕ) : ℝ))⁻¹ with hc
  set e : Nat.smoothNumbers (z + 1) × ℕ → ℝ := fun x ↦
    primeProdBelow x.2 + (primorialBelow x.2).totient with he
  set T : Nat.smoothNumbers (z + 1) × ℕ → ℕ → Finset ℕ := fun x N ↦
    (range N).filter (fun m ↦ ∃ r, m = (x.1 : ℕ) * x.2 * r ∧
      Nat.Coprime (primorialBelow x.2) r) with hT
  have hsumG : ∑ a ∈ F, ((a : ℕ) : ℝ)⁻¹ * ∑ p ∈ Pz,
      (if Real.log n - Real.log p ∈ fordSetOpen a then primeProdBelow p * (p : ℝ)⁻¹ else 0) =
      ∑ x ∈ G, c x := by
    rw [hG, Finset.sum_filter, Finset.sum_product]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp [hc, mul_comm]
  rw [hsumG]
  have hmemG : ∀ x ∈ G, x.2.Prime ∧ z < x.2 ∧ x.2 ≤ 2 * n ∧
      Real.log n - Real.log x.2 ∈ fordSetOpen x.1 := by
    intro x hx
    rw [hG, mem_filter, mem_product, hPz, mem_filter, mem_Ioc] at hx
    exact ⟨hx.1.2.2, hx.1.2.1.1, hx.1.2.1.2, hx.2⟩
  -- each `T x N` lies in the counted set
  have hsubE : ∀ N : ℕ, ∀ x ∈ G, T x N ⊆ (range N).filter (· ∈ withDivisorIn n) := by
    intro N x hx m hm
    obtain ⟨hp, hzp, -, hcond⟩ := hmemG x hx
    rw [hT, mem_filter] at hm
    obtain ⟨hmN, r, rfl, -⟩ := hm
    refine mem_filter.mpr ⟨hmN, ?_⟩
    simp only [fordSetOpen, Set.mem_iUnion, Set.mem_Ioo] at hcond
    obtain ⟨d, hd, h1, h2⟩ := hcond
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
    have hppos : (0 : ℝ) < x.2 := by exact_mod_cast hp.pos
    refine ⟨d * x.2, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, ?_⟩
    · have hn0 : 0 < n := by
        by_contra hn0
        push Not at hn0
        have : n = 0 := by omega
        subst this
        simp only [Nat.cast_zero, Real.log_zero, zero_sub] at h1 h2
        have hp1 : (1 : ℝ) < x.2 := by exact_mod_cast hp.one_lt
        have hlp : 0 < Real.log x.2 := Real.log_pos hp1
        have hld : Real.log d < Real.log 2 - Real.log x.2 := by linarith
        have : (d : ℝ) < 2 / x.2 := by
          rw [← Real.log_div (by norm_num) hppos.ne'] at hld
          exact (Real.log_lt_log_iff hdpos (by positivity)).mp hld
        have h2p : (2 : ℝ) / x.2 ≤ 1 := by
          rw [div_le_one hppos]; exact_mod_cast hp.two_le
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
        linarith
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
      have : Real.log n < Real.log (d * x.2) := by
        rw [Real.log_mul hdpos.ne' hppos.ne']; linarith
      have := (Real.log_lt_log_iff hnpos (by positivity)).mp this
      exact_mod_cast this
    · have hn0 : 0 < n := by
        by_contra hn0
        have : n = 0 := by omega
        subst this
        simp only [Nat.cast_zero, Real.log_zero, zero_sub] at h1 h2
        have hp1 : (1 : ℝ) < x.2 := by exact_mod_cast hp.one_lt
        have hld : Real.log d < Real.log 2 - Real.log x.2 := by linarith
        have : (d : ℝ) < 2 / x.2 := by
          rw [← Real.log_div (by norm_num) hppos.ne'] at hld
          exact (Real.log_lt_log_iff hdpos (by positivity)).mp hld
        have h2p : (2 : ℝ) / x.2 ≤ 1 := by
          rw [div_le_one hppos]; exact_mod_cast hp.two_le
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
        linarith
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
      have : Real.log (d * x.2) < Real.log (2 * n) := by
        rw [Real.log_mul hdpos.ne' hppos.ne', Real.log_mul (by norm_num) hnpos.ne']; linarith
      have := (Real.log_lt_log_iff (by positivity) (by positivity)).mp this
      exact_mod_cast this
    · obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hd
      exact ⟨k * r, by rw [hk]; ring⟩
  have hdisj : ∀ N : ℕ, (G : Set (Nat.smoothNumbers (z + 1) × ℕ)).PairwiseDisjoint (T · N) := by
    intro N x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro m hmx hmy
    obtain ⟨hpx, hzx, -, -⟩ := hmemG x hx
    obtain ⟨hpy, hzy, -, -⟩ := hmemG y hy
    rw [hT, mem_filter] at hmx hmy
    obtain ⟨-, r, rfl, hr⟩ := hmx
    obtain ⟨-, r', hrr, hr'⟩ := hmy
    obtain ⟨h1, h2⟩ := eq_of_mul_prime_mul x.1.2 y.1.2 hpx hpy hzx hzy hr hr' hrr
    exact hxy (Prod.ext (Subtype.ext h1) h2)
  have hlow : ∀ N : ℕ, ∑ x ∈ G, ((T x N).card : ℝ) ≤
      (((range N).filter (· ∈ withDivisorIn n)).card : ℝ) := by
    intro N
    have h1 := card_biUnion (hdisj N)
    have h2 : (G.biUnion (T · N)).card ≤ ((range N).filter (· ∈ withDivisorIn n)).card :=
      card_le_card (biUnion_subset.mpr (hsubE N))
    rw [h1] at h2
    exact_mod_cast h2
  have hTx : ∀ N : ℕ, ∀ x ∈ G, (N : ℝ) * c x - e x ≤ ((T x N).card : ℝ) := by
    intro N x hx
    obtain ⟨hp, -, -, -⟩ := hmemG x hx
    have ha0 : (x.1 : ℕ) ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers x.1.2
    have hap : 0 < (x.1 : ℕ) * x.2 := Nat.pos_of_ne_zero (mul_ne_zero ha0 hp.ne_zero)
    set X := N / ((x.1 : ℕ) * x.2)
    have hinj : ((range X).filter (Nat.Coprime (primorialBelow x.2))).card ≤ (T x N).card := by
      refine card_le_card_of_injOn (fun r ↦ (x.1 : ℕ) * x.2 * r) (fun r hr ↦ ?_) ?_
      · rw [mem_coe, mem_filter, mem_range] at hr
        rw [mem_coe, hT, mem_filter, mem_range]
        refine ⟨?_, r, rfl, hr.2⟩
        have h1 : (r + 1) * ((x.1 : ℕ) * x.2) ≤ N :=
          (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr.1)).trans (Nat.div_mul_le_self N _)
        have h2 : (x.1 : ℕ) * x.2 * r < (r + 1) * ((x.1 : ℕ) * x.2) := by nlinarith
        change (x.1 : ℕ) * x.2 * r < N
        omega
      · intro r _ r' _ hrr
        exact Nat.eq_of_mul_eq_mul_left hap hrr
    have hcop := card_coprime_ge (primorialBelow x.2) X (primorialBelow_pos x.2)
    have hW : ((primorialBelow x.2).totient : ℝ) / (primorialBelow x.2) = primeProdBelow x.2 := by
      have hP0 : (primorialBelow x.2 : ℝ) ≠ 0 := by exact_mod_cast (primorialBelow_pos _).ne'
      rw [totient_primorialBelow]; field_simp
    rw [hW] at hcop
    have hX : (N : ℝ) / ((x.1 : ℕ) * x.2) - 1 ≤ X := by
      have h4 : N < (X + 1) * ((x.1 : ℕ) * x.2) := by
        have := Nat.lt_div_mul_add (a := N) hap
        rw [add_mul, one_mul]; omega
      have hpos : (0 : ℝ) < (x.1 : ℕ) * x.2 := by exact_mod_cast hap
      have h5 : (N : ℝ) < ((X : ℝ) + 1) * ((x.1 : ℕ) * x.2) := by exact_mod_cast h4
      rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
      linarith
    have hW0 : 0 ≤ primeProdBelow x.2 := (primeProdBelow_pos _).le
    have h6 : ((N : ℝ) / ((x.1 : ℕ) * x.2) - 1) * primeProdBelow x.2 ≤ X * primeProdBelow x.2 :=
      mul_le_mul_of_nonneg_right hX hW0
    have h7 : (N : ℝ) * c x = (N : ℝ) / ((x.1 : ℕ) * x.2) * primeProdBelow x.2 := by
      simp only [hc]; field_simp
    have h8 : ((((range X).filter (Nat.Coprime (primorialBelow x.2))).card : ℕ) : ℝ) ≤
        ((T x N).card : ℝ) := by exact_mod_cast hinj
    simp only [he]
    nlinarith
  have hlim : Tendsto (fun N : ℕ ↦ ∑ x ∈ G, c x - (∑ x ∈ G, e x) / N) atTop
      (𝓝 (∑ x ∈ G, c x)) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (∑ x ∈ G, e x))
    simpa using (tendsto_const_nhds (x := ∑ x ∈ G, c x)).sub this
  refine le_of_tendsto_of_tendsto hlim (tendsto_card_withDivisorIn n) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ x ∈ G, ((N : ℝ) * c x - e x) ≤ (((range N).filter (· ∈ withDivisorIn n)).card : ℝ) :=
    (sum_le_sum fun x hx ↦ hTx N x hx).trans (hlow N)
  rw [sum_sub_distrib, ← mul_sum] at h1
  rw [le_div_iff₀ hN', sub_mul, div_mul_cancel₀ _ hN'.ne']
  linarith

/- Prime number theorem: `θ(√2 Y) - θ(Y) ≥ Y/5` for large `Y`. -/
theorem theta_sqrt_two_mul_sub_ge : ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
    Y / 5 ≤ Chebyshev.theta (Real.sqrt 2 * Y) - Chebyshev.theta Y := by
  have h := Chebyshev.tendsto_theta_div_atTop
  have hev : ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x / x - 1| < 0.05 := by
    have := (Metric.tendsto_nhds.mp h) 0.05 (by norm_num)
    filter_upwards [this] with x hx
    rwa [Real.dist_eq] at hx
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  have hs2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  refine ⟨max X₀ 1, le_max_right _ _, fun Y hY ↦ ?_⟩
  have hY1 : 1 ≤ Y := (le_max_right _ _).trans hY
  have hYX : X₀ ≤ Y := (le_max_left _ _).trans hY
  have hY2 : X₀ ≤ Real.sqrt 2 * Y := hYX.trans (by nlinarith)
  obtain ⟨h1, -⟩ := hX₀ Y hYX
  obtain ⟨h2, -⟩ := hX₀ (Real.sqrt 2 * Y) hY2
  have hYpos : 0 < Y := by linarith
  have hY2pos : 0 < Real.sqrt 2 * Y := by positivity
  rw [abs_lt] at h1 h2
  have h3 : Chebyshev.theta Y ≤ 1.05 * Y := by
    have := h1.2; rw [sub_lt_iff_lt_add, div_lt_iff₀ hYpos] at this; linarith
  have h4 : 0.95 * (Real.sqrt 2 * Y) ≤ Chebyshev.theta (Real.sqrt 2 * Y) := by
    have := h2.1; rw [lt_sub_iff_add_lt, lt_div_iff₀ hY2pos] at this; linarith
  nlinarith

/- `θ(√2 Y) - θ(Y)` as a sum over the primes in `(⌊Y⌋, ⌊√2 Y⌋]`. -/
theorem theta_sub_eq_sum {Y : ℝ} (hY : 0 ≤ Y) :
    Chebyshev.theta (Real.sqrt 2 * Y) - Chebyshev.theta Y =
      ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Real.sqrt 2 * Y⌋₊).filter Nat.Prime, Real.log p := by
  have hle : ⌊Y⌋₊ ≤ ⌊Real.sqrt 2 * Y⌋₊ := Nat.floor_le_floor (by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith)
  rw [Chebyshev.theta, Chebyshev.theta, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hle, add_sub_cancel_left]

/- The `k`-th cell of ratio `√2` below `2n`, as a set of primes. -/
noncomputable def cellPrimes (n k : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊2 * (n : ℝ) / Real.sqrt 2 ^ (k + 1)⌋₊
    ⌊Real.sqrt 2 * (2 * (n : ℝ) / Real.sqrt 2 ^ (k + 1))⌋₊).filter Nat.Prime

theorem mem_cellPrimes {n k p : ℕ} (hp : p ∈ cellPrimes n k) :
    p.Prime ∧ 2 * (n : ℝ) / Real.sqrt 2 ^ (k + 1) < p ∧
      (p : ℝ) ≤ Real.sqrt 2 * (2 * (n : ℝ) / Real.sqrt 2 ^ (k + 1)) := by
  rw [cellPrimes, mem_filter, mem_Ioc] at hp
  refine ⟨hp.2, Nat.lt_of_floor_lt hp.1.1, ?_⟩
  exact (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (by positivity))

/- In log scale the `k`-th cell is `log n - log p ∈ [(k-2)h, (k-1)h)` with `h = (log 2)/2`. -/
theorem log_sub_mem_cell {n k p : ℕ} (hn : 1 ≤ n) (hp : p ∈ cellPrimes n k) :
    Real.log n - Real.log p ∈ Set.Ico (k * (Real.log 2 / 2) - 2 * (Real.log 2 / 2))
      ((k + 1) * (Real.log 2 / 2) - 2 * (Real.log 2 / 2)) := by
  obtain ⟨hpp, h1, h2⟩ := mem_cellPrimes hp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
    rw [Real.log_sqrt (by norm_num)]
  have hY : Real.log (2 * (n : ℝ) / Real.sqrt 2 ^ (k + 1)) =
      Real.log 2 + Real.log n - (k + 1) * (Real.log 2 / 2) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hn0.ne',
      Real.log_pow, hs]; push_cast; ring
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hl1 := Real.log_lt_log (by positivity) h1
  have hl2 := Real.log_le_log hp0 h2
  rw [hY] at hl1
  rw [Real.log_mul (by positivity) (by positivity), hY, hs] at hl2
  rw [Set.mem_Ico]
  constructor <;> linarith

open scoped Classical in
/- **Primes in `ℒ°(a)`.** For `a ≤ √n` the primes `p` with `log (n/p) ∈ ℒ°(a)` exceed `√n`; a
maximal disjoint family of the intervals `(n/d, 2n/d)`, `d ∣ a`, has at least `L(a)/(3 log 2)`
members, each holding `≫ n/(d log n)` primes (prime number theorem), and
`∏_{q<p}(1-1/q) ≫ 1/log p` (Mertens). -/
theorem sum_primes_fordSetOpen_ge : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ z a : ℕ, z * z ≤ n →
    1 ≤ a → a * a ≤ n →
    c * fordMeasure a / Real.log n ^ 2 ≤ ∑ p ∈ (Finset.Ioc z (2 * n)).filter Nat.Prime,
      (if Real.log n - Real.log p ∈ fordSetOpen a then primeProdBelow p * (p : ℝ)⁻¹ else 0) := by
  classical
  obtain ⟨Y₀, hY₀1, hY₀⟩ := theta_sqrt_two_mul_sub_ge
  obtain ⟨C₁, hC₁, hW⟩ := primeProdBelow_ge
  set h := Real.log 2 / 2 with hh
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hh0 : 0 < h := by positivity
  have hs2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2' : Real.sqrt 2 ≤ 1.42 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨1 / (3 * h * (20 * Real.sqrt 2 * C₁)), by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (⌈2 * Y₀ ^ 2⌉₊ + 2), hlog.eventually_gt_atTop 0]
    with n hn hlogn z a hzz ha1 haa
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnY : 2 * Y₀ ^ 2 ≤ n := by
    have := Nat.le_ceil (2 * Y₀ ^ 2)
    have h' : (⌈2 * Y₀ ^ 2⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈2 * Y₀ ^ 2⌉₊ ≤ n by omega)
    linarith
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have haa' : (a : ℝ) * a ≤ n := by exact_mod_cast haa
  have hzz' : (z : ℝ) * z ≤ n := by exact_mod_cast hzz
  -- cells fully inside `ℒ°(a)`
  set K := ⌊Real.log a / h⌋₊ + 2 with hK
  set Cset := (Finset.range K).filter (fun k : ℕ ↦
    Set.Ico (k * h - 2 * h) ((k + 1) * h - 2 * h) ⊆ fordSetOpen a) with hCset
  -- (A) `L(a) ≤ 3 h |C|`
  have hA : fordMeasure a ≤ 3 * h * Cset.card := by
    have hcov : fordSetOpen a ⊆
        ⋃ k ∈ Cset, Set.Ico ((k - 1) * h - 2 * h) ((k + 2) * h - 2 * h) := by
      intro t ht
      simp only [fordSetOpen, Set.mem_iUnion, Set.mem_Ioo] at ht
      obtain ⟨d, hd, h1, h2⟩ := ht
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      have hsd : 0 ≤ Real.log d := Real.log_nonneg hd1
      have hda : Real.log d ≤ Real.log a :=
        Real.log_le_log (by linarith) (by exact_mod_cast Nat.divisor_le hd)
      set m := ⌊Real.log d / h⌋₊ with hm
      have hm1 : (m : ℝ) ≤ Real.log d / h := Nat.floor_le (by positivity)
      have hm2 : Real.log d / h < m + 1 := Nat.lt_floor_add_one _
      have hm1' : (m : ℝ) * h ≤ Real.log d := by rwa [le_div_iff₀ hh0] at hm1
      have hm2' : Real.log d < (m + 1) * h := by rwa [div_lt_iff₀ hh0] at hm2
      simp only [Set.mem_iUnion, Set.mem_Ico]
      refine ⟨m + 1, ?_, ?_, ?_⟩
      · rw [hCset, mem_filter, mem_range]
        refine ⟨?_, ?_⟩
        · have : m ≤ ⌊Real.log a / h⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right hda hh0.le)
          omega
        · intro u hu
          rw [Set.mem_Ico] at hu
          push_cast at hu
          simp only [fordSetOpen, Set.mem_iUnion, Set.mem_Ioo]
          refine ⟨d, hd, ?_, ?_⟩ <;> nlinarith
      · push_cast; nlinarith
      · push_cast; nlinarith
    calc fordMeasure a = (MeasureTheory.volume (fordSetOpen a)).toReal := by
          rw [volume_fordSetOpen]; rfl
      _ ≤ (MeasureTheory.volume (⋃ k ∈ Cset,
            Set.Ico ((k - 1) * h - 2 * h) ((k + 2) * h - 2 * h))).toReal := by
          refine ENNReal.toReal_mono ?_ (MeasureTheory.measure_mono hcov)
          refine ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_biUnion_finset_le _ _) ?_)
          exact ENNReal.sum_lt_top.mpr fun k _ ↦ by simp
      _ ≤ (∑ k ∈ Cset, MeasureTheory.volume
            (Set.Ico ((k - 1) * h - 2 * h) ((k + 2) * h - 2 * h))).toReal := by
          refine ENNReal.toReal_mono ?_ (MeasureTheory.measure_biUnion_finset_le _ _)
          exact ENNReal.sum_ne_top.mpr fun k _ ↦ by simp
      _ = 3 * h * Cset.card := by
          rw [ENNReal.toReal_sum (fun k _ ↦ by simp)]
          simp only [Real.volume_Ico]
          rw [Finset.sum_congr rfl fun k _ ↦ by
            rw [ENNReal.toReal_ofReal (by nlinarith)]]
          have h3 : ∀ k ∈ Cset, ((k : ℝ) + 2) * h - 2 * h - ((k - 1) * h - 2 * h) = 3 * h :=
            fun k _ ↦ by ring
          rw [Finset.sum_congr rfl h3, sum_const, nsmul_eq_mul]
          ring
  -- (B) each cell of `C` contributes
  have hB : ∀ k ∈ Cset, cellPrimes n k ⊆ ((Finset.Ioc z (2 * n)).filter Nat.Prime).filter
      (fun p : ℕ ↦ Real.log n - Real.log p ∈ fordSetOpen a) := by
    intro k hk p hp
    have hcell := (mem_filter.mp hk).2
    have hmem := log_sub_mem_cell (by omega : 1 ≤ n) hp
    have hcond : Real.log n - Real.log p ∈ fordSetOpen a := hcell hmem
    obtain ⟨hpp, -, -⟩ := mem_cellPrimes hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hbd := fordSetOpen_subset a hcond
    have hbd' := fordSet_subset a hbd
    rw [Set.mem_Ico] at hbd'
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hpp⟩, hcond⟩
    · -- `p > n/a ≥ √n ≥ z`
      have h1 : Real.log n < Real.log (a * p) := by
        rw [Real.log_mul ha0.ne' hp0.ne']; linarith [hbd'.2]
      have h2 : (n : ℝ) < a * p := (Real.log_lt_log_iff hn0 (by positivity)).mp h1
      have h3 : (z : ℝ) < p := by
        by_contra hc
        push Not at hc
        have h5 : (z : ℝ) * z * (a * a) ≤ n * n :=
          mul_le_mul hzz' haa' (by positivity) (by positivity)
        have h4 : (n : ℝ) < a * z := lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left hc ha0.le)
        have h6 := mul_self_lt_mul_self hn0.le h4
        have h7 : ((a : ℝ) * z) * (a * z) = z * z * (a * a) := by ring
        linarith
      exact_mod_cast h3
    · have h1 : Real.log p ≤ Real.log (2 * n) := by
        rw [Real.log_mul (by norm_num) hn0.ne']; linarith [hbd'.1]
      have h2 : (p : ℝ) ≤ 2 * n := (Real.log_le_log_iff hp0 (by positivity)).mp h1
      exact_mod_cast h2
  have hcellsum : ∀ k ∈ Cset, 1 / (20 * Real.sqrt 2 * C₁ * Real.log n ^ 2) ≤
      ∑ p ∈ cellPrimes n k, primeProdBelow p * (p : ℝ)⁻¹ := by
    intro k hk
    set Y := 2 * (n : ℝ) / Real.sqrt 2 ^ (k + 1) with hYdef
    have hY0 : 0 < Y := by positivity
    -- `Y > n/(√2 a) ≥ √(n/2) ≥ Y₀`
    have hcell := (mem_filter.mp hk).2
    have hkt : (k : ℝ) * h - 2 * h ∈ fordSetOpen a :=
      hcell (Set.mem_Ico.mpr ⟨le_rfl, by linarith⟩)
    have hkt' := (fordSet_subset a (fordSetOpen_subset a hkt)).2
    have hYY₀ : Y₀ ≤ Y := by
      have hlY : Real.log Y = Real.log 2 + Real.log n - (k + 1) * h := by
        rw [hYdef, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num)
          hn0.ne', Real.log_pow, Real.log_sqrt (by norm_num)]; push_cast; ring
      have h1 : Real.log (n / (Real.sqrt 2 * a)) < Real.log Y := by
        rw [hlY, Real.log_div hn0.ne' (by positivity), Real.log_mul (by positivity) ha0.ne',
          Real.log_sqrt (by norm_num)]
        linarith
      have h2 : n / (Real.sqrt 2 * a) < Y := (Real.log_lt_log_iff (by positivity) hY0).mp h1
      have h3 : Y₀ ≤ n / (Real.sqrt 2 * a) := by
        rw [le_div_iff₀ (by positivity)]
        have hY0' : 0 ≤ Y₀ := by linarith
        have h4 : (Y₀ * (Real.sqrt 2 * a)) ^ 2 ≤ (n : ℝ) ^ 2 := by
          have : (Y₀ * (Real.sqrt 2 * a)) ^ 2 = 2 * Y₀ ^ 2 * (a * a) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
          rw [this]
          calc 2 * Y₀ ^ 2 * (a * a) ≤ n * n :=
                mul_le_mul hnY haa' (by positivity) (by positivity)
            _ = (n : ℝ) ^ 2 := by ring
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h4
      linarith
    have hθ := hY₀ Y hYY₀
    rw [theta_sub_eq_sum hY0.le] at hθ
    have hcp : cellPrimes n k = (Finset.Ioc ⌊Y⌋₊ ⌊Real.sqrt 2 * Y⌋₊).filter Nat.Prime := rfl
    have hlog2n : Real.log (2 * n) ≤ 2 * Real.log n := by
      rw [Real.log_mul (by norm_num) hn0.ne']
      have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      linarith
    have hterm : ∀ p ∈ cellPrimes n k, Real.log p / (C₁ * (2 * Real.log n) ^ 2 *
        (Real.sqrt 2 * Y)) ≤ primeProdBelow p * (p : ℝ)⁻¹ := by
      intro p hp
      obtain ⟨hpp, h1, h2⟩ := mem_cellPrimes hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpp.one_lt)
      have hWp := hW p hpp.two_le
      have hp2n : (p : ℝ) ≤ 2 * n := by
        have := (hB k hk) hp
        rw [mem_filter, mem_filter, mem_Ioc] at this
        exact_mod_cast this.1.1.2
      have hlp2 : Real.log p ≤ 2 * Real.log n := (Real.log_le_log hp0 hp2n).trans hlog2n
      calc Real.log p / (C₁ * (2 * Real.log n) ^ 2 * (Real.sqrt 2 * Y)) ≤
          Real.log p / (C₁ * Real.log p ^ 2 * p) := by
            apply div_le_div_of_nonneg_left hlp.le (by positivity)
            apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlp.le hlp2 2)
              (by positivity)) h2 hp0.le (by positivity)
        _ = 1 / (C₁ * Real.log p) * (p : ℝ)⁻¹ := by field_simp
        _ ≤ primeProdBelow p * (p : ℝ)⁻¹ := by gcongr
    calc 1 / (20 * Real.sqrt 2 * C₁ * Real.log n ^ 2) ≤
        (Y / 5) / (C₁ * (2 * Real.log n) ^ 2 * (Real.sqrt 2 * Y)) := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          ring_nf; nlinarith [Real.sqrt_nonneg 2]
      _ ≤ (∑ p ∈ cellPrimes n k, Real.log p) /
          (C₁ * (2 * Real.log n) ^ 2 * (Real.sqrt 2 * Y)) := by
          rw [hcp]; gcongr
      _ = ∑ p ∈ cellPrimes n k, Real.log p / (C₁ * (2 * Real.log n) ^ 2 * (Real.sqrt 2 * Y)) := by
          rw [sum_div]
      _ ≤ _ := sum_le_sum hterm
  have hdisj : (Cset : Set ℕ).PairwiseDisjoint (cellPrimes n) := by
    intro k hk k' hk' hkk'
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    have h1 := log_sub_mem_cell (by omega : 1 ≤ n) hp
    have h2 := log_sub_mem_cell (by omega : 1 ≤ n) hp'
    rw [Set.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hkk' with hlt | hlt
    · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hlt
      nlinarith
    · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      nlinarith
  set T := ((Finset.Ioc z (2 * n)).filter Nat.Prime).filter
      (fun p : ℕ ↦ Real.log n - Real.log p ∈ fordSetOpen a) with hT
  have hsumT : ∑ p ∈ (Finset.Ioc z (2 * n)).filter Nat.Prime,
      (if Real.log n - Real.log p ∈ fordSetOpen a then primeProdBelow p * (p : ℝ)⁻¹ else 0) =
      ∑ p ∈ T, primeProdBelow p * (p : ℝ)⁻¹ := by
    rw [hT]; exact (Finset.sum_filter _ _).symm
  rw [hsumT]
  have hnonneg : ∀ p ∈ T, 0 ≤ primeProdBelow p * (p : ℝ)⁻¹ := fun p _ ↦
    mul_nonneg (primeProdBelow_pos p).le (by positivity)
  have hsubT : Cset.biUnion (cellPrimes n) ⊆ T := biUnion_subset.mpr hB
  have key : fordMeasure a / (3 * h) ≤ Cset.card := by
    rw [div_le_iff₀ (by positivity)]; linarith
  calc 1 / (3 * h * (20 * Real.sqrt 2 * C₁)) * fordMeasure a / Real.log n ^ 2
      = fordMeasure a / (3 * h) * (1 / (20 * Real.sqrt 2 * C₁ * Real.log n ^ 2)) := by
        field_simp
    _ ≤ Cset.card * (1 / (20 * Real.sqrt 2 * C₁ * Real.log n ^ 2)) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = ∑ k ∈ Cset, 1 / (20 * Real.sqrt 2 * C₁ * Real.log n ^ 2) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Cset, ∑ p ∈ cellPrimes n k, primeProdBelow p * (p : ℝ)⁻¹ := sum_le_sum hcellsum
    _ = ∑ p ∈ Cset.biUnion (cellPrimes n), primeProdBelow p * (p : ℝ)⁻¹ :=
        (sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ T, primeProdBelow p * (p : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsubT fun p hp _ ↦ hnonneg p hp

/- **Ford's lower bound** for the density of the integers with a divisor in `(n, 2n)`. -/
theorem le_dyadicDensity :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * fordBound n ≤ dyadicDensity n := by
  classical
  obtain ⟨c₁, hc₁, h₁⟩ := sum_primes_fordSetOpen_ge
  obtain ⟨c₂, hc₂, h₂⟩ := fordMeasure_tsum_ge
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, ?_⟩
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h₁, h₂, hlog.eventually_gt_atTop 1, eventually_ge_atTop 1] with n hn1 hn2 hl hn
  set z := Nat.sqrt (Nat.sqrt n) with hz
  have hzz : z * z ≤ n := (Nat.sqrt_le _).trans (Nat.sqrt_le_self n)
  set f : Nat.smoothNumbers (z + 1) → ℝ := fun a ↦ ((a : ℕ) : ℝ)⁻¹ *
      ∑ p ∈ (Finset.Ioc z (2 * n)).filter Nat.Prime,
        (if Real.log n - Real.log p ∈ fordSetOpen a then primeProdBelow p * (p : ℝ)⁻¹ else 0)
    with hf
  set g : Nat.smoothNumbers (z + 1) → ℝ := fun a ↦
      (if (a : ℕ) * a ≤ n then fordMeasure a / (a : ℕ) else 0) with hg
  have hL0 : 0 < Real.log n := by linarith
  have hfg : ∀ a, c₁ / Real.log n ^ 2 * g a ≤ f a := by
    intro a
    have ha1 : 1 ≤ (a : ℕ) := Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_mem_smoothNumbers a.2)
    have ha0 : (0 : ℝ) < (a : ℕ) := by exact_mod_cast ha1
    simp only [hg, hf]
    split_ifs with haa
    · have := hn1 z a hzz ha1 haa
      calc c₁ / Real.log n ^ 2 * (fordMeasure a / (a : ℕ)) =
          ((a : ℕ) : ℝ)⁻¹ * (c₁ * fordMeasure a / Real.log n ^ 2) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    · rw [mul_zero]
      refine mul_nonneg (by positivity) (sum_nonneg fun p _ ↦ ?_)
      split_ifs
      · exact mul_nonneg (primeProdBelow_pos p).le (by positivity)
      · exact le_rfl
  have hg_sum : Summable g := by
    refine summable_of_ne_finset_zero (s := (Finset.range (n + 1)).subtype
      (· ∈ Nat.smoothNumbers (z + 1))) fun a ha ↦ ?_
    simp only [Finset.mem_subtype, Finset.mem_range, not_lt] at ha
    simp only [hg]
    rw [ite_eq_right]
    intro haa
    have : (a : ℕ) ≤ (a : ℕ) * a := Nat.le_mul_self _
    omega
  have hf_nonneg : ∀ a, 0 ≤ f a := fun a ↦ by
    simp only [hf]
    refine mul_nonneg (by positivity) (sum_nonneg fun p _ ↦ ?_)
    split_ifs
    · exact mul_nonneg (primeProdBelow_pos p).le (by positivity)
    · exact le_rfl
  have hf_sum : Summable f := by
    refine ((summable_inv_smoothNumbers (z + 1)).mul_right
      ((((Finset.Ioc z (2 * n)).filter Nat.Prime).card : ℝ))).of_nonneg_of_le hf_nonneg ?_
    intro a
    simp only [hf]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ ∑ p ∈ (Finset.Ioc z (2 * n)).filter Nat.Prime, (1 : ℝ) := by
          refine sum_le_sum fun p hp ↦ ?_
          have hp' := (Finset.mem_filter.mp hp).2
          split_ifs
          · have h1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp'.one_lt.le)
            have h2 := primeProdBelow_le_one p
            have h3 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
            nlinarith [(primeProdBelow_pos p).le]
          · exact zero_le_one
      _ = _ := by simp
  have hV : 0 < Real.log (Real.log n) := Real.log_pos hl
  have hkey : c₁ * c₂ * fordBound n = c₁ / Real.log n ^ 2 *
      (c₂ * Real.log n ^ (2 - fordExponent) * Real.log (Real.log n) ^ (-(3 / 2 : ℝ))) := by
    unfold fordBound
    rw [Real.rpow_sub hL0, Real.rpow_neg hV.le, Real.rpow_two]
    have h1 : 0 < Real.log n ^ fordExponent := Real.rpow_pos_of_pos hL0 _
    have h2 : 0 < Real.log (Real.log n) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hV _
    field_simp
  calc c₁ * c₂ * fordBound n = c₁ / Real.log n ^ 2 *
      (c₂ * Real.log n ^ (2 - fordExponent) * Real.log (Real.log n) ^ (-(3 / 2 : ℝ))) := hkey
    _ ≤ c₁ / Real.log n ^ 2 * ∑' a, g a :=
        mul_le_mul_of_nonneg_left hn2 (by positivity)
    _ = ∑' a, c₁ / Real.log n ^ 2 * g a := tsum_mul_left.symm
    _ ≤ ∑' a, f a := Summable.tsum_le_tsum hfg (hg_sum.mul_left _) hf_sum
    _ ≤ dyadicDensity n := tsum_le_dyadicDensity n z

theorem dyadicDensity_isTheta_fordBound : dyadicDensity =Θ[atTop] fordBound := by
  obtain ⟨C, hC⟩ := dyadicDensity_le
  obtain ⟨c, hc, hc'⟩ := le_dyadicDensity
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < fordBound n :=
    (eventually_ge_atTop 16).mono fun n hn ↦ fordBound_pos hn
  refine ⟨IsBigO.of_bound C ?_, IsBigO.of_bound c⁻¹ ?_⟩
  · filter_upwards [hC, hpos] with n h1 h2
    rw [Real.norm_of_nonneg (dyadicDensity_nonneg n), Real.norm_of_nonneg h2.le]
    exact h1
  · filter_upwards [hc', hpos] with n h1 h2
    rw [Real.norm_of_nonneg (dyadicDensity_nonneg n), Real.norm_of_nonneg h2.le]
    rw [le_inv_mul_iff₀ hc]
    exact h1

end MathlibExt.NumberTheory.DivisorInDyadicInterval

namespace MathlibExt.NumberTheory.DivisorInDyadicIntervalErdosProblem446Wanted

open DivisorInDyadicInterval

/--
Resolved true: Ford determined the growth rate `δ(n) ≍ (log n)^{-α} (log log n)^{-3/2}` with `α =
1 - (1 + log log 2)/log 2 = 0.086…`, refining Erdős's `δ(n) = (log n)^{-α + o(1)}` and Tenenbaum's
estimates (erdosproblems.com/446). Source: T. F. Bloom, Erdős Problems, Problem #446,
https://www.erdosproblems.com/446 (status SOLVED); resolution: K. Ford, The distribution of
integers with a divisor in a given interval, Ann. of Math. (2) 168 (2008), 367-433, δ(n) ≍ (log
n)^{-α} (log log n)^{-3/2}, and δ_r(n) ≫_r δ(n) (erdosproblems.com/446).
-/
public theorem dyadicDivisorDensityGrowth_holds : dyadicDivisorDensityGrowth :=
  ⟨dyadicDensity, hasDensity_withDivisorIn, dyadicDensity_isTheta_fordBound⟩

end MathlibExt.NumberTheory.DivisorInDyadicIntervalErdosProblem446Wanted
