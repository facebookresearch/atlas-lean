/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import MathlibExt.Analysis.SpecialFunctions.Gamma.IterateRpow

/-!
# Iterated factorials as base-10 power towers

For natural starting values at least `3`, iterated factorials have base-10 power-tower
representations with increasing, convergent seeds and an asymptotic ratio at the limiting seed.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Theorem 5 (`jis-2025-25.2.8-thm-5`).
-/

namespace MetaMathlibExt

open Real Filter Topology

private theorem iterate_factorial_growth {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    k + n ≤ Nat.factorial^[n] k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := Nat.lt_factorial_self (by omega : 3 ≤ Nat.factorial^[n] k)
    omega

private theorem iterate_factorial_tendsto {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ => ((Nat.factorial^[n] k : ℕ) : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop_mono (fun n => (Nat.le_add_left n k).trans (iterate_factorial_growth hk n))
  exact tendsto_id

private theorem log_factorial_bounds {m : ℕ} :
    (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) ∧
      Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hfpos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  constructor
  · have h := div_exp_one_rpow_lt_Gamma_add_one (by exact_mod_cast hm : (1 : ℝ) ≤ m)
    rw [Real.Gamma_nat_eq_factorial] at h
    have hl := (Real.log_lt_log (by positivity : (0 : ℝ) < ((m : ℝ) / Real.exp 1) ^ (m : ℝ)) h).le
    rw [Real.log_rpow (by positivity), Real.log_div hmpos.ne' (Real.exp_pos 1).ne',
      Real.log_exp] at hl
    nlinarith
  · have h : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
    simpa only [Real.log_pow] using Real.log_le_log hfpos h

private theorem log_factorial_asymptotic :
    Tendsto (fun m : ℕ => Real.log (m.factorial : ℝ) / ((m : ℝ) * Real.log m))
      atTop (𝓝 1) := by
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun m : ℕ => 1 - 1 / Real.log (m : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hlog)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlogpos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm : (1 : ℝ) < m)
    have hb := (log_factorial_bounds (m := m)).1
    apply (le_div_iff₀ (mul_pos hmpos hlogpos)).2
    convert hb using 1
    field_simp
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlogpos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm : (1 : ℝ) < m)
    exact (div_le_one (mul_pos hmpos hlogpos)).2 (log_factorial_bounds (m := m)).2

private theorem factorial_mul_sq_bound {m : ℕ} :
    (m.factorial : ℝ) * (m : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ m := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m <;> norm_num
  have hfac : m.factorial ≤ 2 * m ^ (m - 2) := calc
    _ = (2 : ℕ).factorial * (3 : ℕ).ascFactorial (m - 2) := by
      rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hm]
    _ ≤ (2 : ℕ).factorial * (2 + (m - 2)) ^ (m - 2) :=
      Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add 2 (m - 2))
    _ = 2 * m ^ (m - 2) := by
      rw [show (2 : ℕ).factorial = 2 by norm_num, Nat.add_sub_of_le hm]
  have h := Nat.mul_le_mul_right (m ^ 2) hfac
  rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hm] at h
  exact_mod_cast h

private theorem factorial_tower_bounds :
    ∀ᶠ m : ℕ in atTop,
      10 ^ (m : ℝ) < (m.factorial : ℝ) ∧
      (m.factorial : ℝ) * Real.log (m.factorial : ℝ) / Real.log 10 ≤
        10 ^ ((m : ℝ) * Real.log m / Real.log 10) ∧
      (m : ℝ) ≤ (m : ℝ) * Real.log m / Real.log 10 := by
  have hten : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ) / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually_lt_const (by positivity : (0 : ℝ) < Real.log 10 / 2),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (10 * Real.exp 1),
    eventually_ge_atTop 10] with m hl hg hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmten : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hsmall : Real.log (m : ℝ) ≤ (m : ℝ) * Real.log 10 / 2 := by
    have h := (div_lt_iff₀ hmpos).mp hl
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hbase : (10 : ℝ) < m / Real.exp 1 := (lt_div_iff₀ (Real.exp_pos 1)).2 hg
    have h := div_exp_one_rpow_lt_Gamma_add_one (by linarith : (1 : ℝ) ≤ m)
    rw [Real.Gamma_nat_eq_factorial] at h
    exact (Real.rpow_lt_rpow (by norm_num) hbase hmpos).trans h
  · have hbound : (m.factorial : ℝ) * Real.log (m.factorial : ℝ) ≤
        (m : ℝ) ^ m * Real.log 10 := calc
      _ ≤ (m.factorial : ℝ) * ((m : ℝ) * Real.log m) :=
        mul_le_mul_of_nonneg_left (log_factorial_bounds (m := m)).2 (by positivity)
      _ ≤ (m.factorial : ℝ) * ((m : ℝ) * ((m : ℝ) * Real.log 10 / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall hmpos.le) (by positivity)
      _ = ((m.factorial : ℝ) * (m : ℝ) ^ 2) * (Real.log 10 / 2) := by ring
      _ ≤ (2 * (m : ℝ) ^ m) * (Real.log 10 / 2) :=
        mul_le_mul_of_nonneg_right (factorial_mul_sq_bound (m := m)) (by positivity)
      _ = (m : ℝ) ^ m * Real.log 10 := by ring
    have heq : (10 : ℝ) ^ ((m : ℝ) * Real.log m / Real.log 10) = (m : ℝ) ^ m := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have h : Real.log 10 * ((m : ℝ) * Real.log m / Real.log 10) =
          Real.log ((m : ℝ) ^ m) := by
        rw [Real.log_pow]
        field_simp
      rw [h, Real.exp_log (pow_pos hmpos m)]
    rw [heq]
    exact (div_le_iff₀ hten).2 hbound
  · apply (le_div_iff₀ hten).2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hmten) hmpos.le

private theorem exists_increasing_tower_seeds (a : ℕ → ℝ)
    (ha : ∀ n, (10 : ℝ) ^ a n < a (n + 1))
    (hupper : ∀ n, a (n + 1) * Real.log (a (n + 1)) / Real.log 10 ≤
      (10 : ℝ) ^ (a n * Real.log (a n) / Real.log 10)) :
    ∃ d : ℕ → ℝ, ∃ L : ℝ,
      (∀ n, a 0 ≤ d n ∧ d n ≤ a 0 * Real.log (a 0) / Real.log 10 ∧
        (fun x : ℝ => 10 ^ x)^[n] (d n) = a n) ∧
      StrictMono d ∧ Tendsto d atTop (𝓝 L) ∧
      (∀ n, (fun x : ℝ => 10 ^ x)^[n] L ≤ a n * Real.log (a n) / Real.log 10) ∧
      (∀ n, Real.logb 10 (a (n + 1)) ≤ (fun x : ℝ => 10 ^ x)^[n] L) := by
  classical
  let f : ℝ → ℝ := fun x => 10 ^ x
  let u : ℝ → ℝ := fun x => x * Real.log x / Real.log 10
  have hf : StrictMono f := Real.strictMono_rpow_of_base_gt_one (by norm_num)
  have hc : Continuous f := continuous_const_rpow (by norm_num : (10 : ℝ) ≠ 0)
  -- `a n ≤ u (a n)`: a failure would propagate to `a (n + 3) > 10`, where `x ≤ u x`
  have hten : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hbig {x : ℝ} (hx : 10 ≤ x) : x ≤ u x := by
    apply (le_div_iff₀ hten).2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hx) (by linarith)
  have hprop (n : ℕ) (h : u (a n) < a n) : u (a (n + 1)) < a (n + 1) :=
    (hupper n).trans_lt ((hf h).trans (ha n))
  have hle : ∀ n, a n ≤ u (a n) := by
    intro n
    by_contra hn
    push Not at hn
    have h1 := hprop n hn
    have h2 := hprop _ h1
    have h3 := hprop _ h2
    have p1 : 0 < a (n + 1) := (Real.rpow_pos_of_pos (by norm_num) _).trans (ha n)
    have p2 : 1 < a (n + 1 + 1) :=
      (Real.one_lt_rpow (by norm_num) p1).trans (ha (n + 1))
    have p3 : 10 < a (n + 1 + 1 + 1) := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10) p2
      rw [Real.rpow_one] at this
      exact this.trans (ha _)
    exact absurd (hbig p3.le) (not_le.2 h3)
  have hlo (n : ℕ) : f^[n] (a 0) ≤ a n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hf.monotone ih).trans (ha n).le
  have hup (n m : ℕ) : u (a (n + m)) ≤ f^[m] (u (a n)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply']
      exact (hupper (n + m)).trans (hf.monotone ih)
  have hex (n : ℕ) : ∃ x ∈ Set.Icc (a 0) (u (a 0)), f^[n] x = a n := by
    apply intermediate_value_Icc (hle 0) (hc.iterate n).continuousOn
    exact ⟨hlo n, (hle n).trans (by simpa using hup 0 n)⟩
  choose d hd using hex
  have hmono : StrictMono d := by
    apply strictMono_nat_of_lt_succ
    intro n
    apply (hf.iterate (n + 1)).lt_iff_lt.mp
    rw [Function.iterate_succ_apply', (hd n).2, (hd (n + 1)).2]
    exact ha n
  have hdt : Tendsto d atTop (𝓝 (⨆ n, d n)) :=
    tendsto_atTop_ciSup hmono.monotone ⟨u (a 0), by
      rintro x ⟨n, rfl⟩
      exact (hd n).1.2⟩
  have hdl (n : ℕ) : d n ≤ ⨆ m, d m := hmono.monotone.ge_of_tendsto hdt n
  refine ⟨d, ⨆ n, d n, fun n => ⟨(hd n).1.1, (hd n).1.2, (hd n).2⟩,
    hmono, hdt, ?_, ?_⟩
  · intro n
    apply le_of_tendsto ((hc.iterate n).tendsto _ |>.comp hdt)
    filter_upwards [eventually_ge_atTop n] with m hm
    apply (hf.iterate (m - n)).le_iff_le.mp
    calc
      f^[m - n] (f^[n] (d m)) = a m := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm, (hd m).2]
      _ ≤ u (a m) := hle m
      _ = u (a (n + (m - n))) := by rw [Nat.add_sub_of_le hm]
      _ ≤ f^[m - n] (u (a n)) := hup n (m - n)
  · intro n
    have he := (hd (n + 1)).2
    rw [Function.iterate_succ_apply'] at he
    rw [← he, Real.logb_rpow (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≠ 1)]
    exact (hf.iterate n).monotone (hdl (n + 1))

private theorem normalize_tower_seeds (d : ℕ → ℝ) (L : ℝ) (hd : StrictMono d)
    (hdt : Tendsto d atTop (𝓝 L)) (hlarge : 1 ≤ d 0) :
    ∃ p M : ℕ, ∃ c : ℝ, ∃ q : ℕ → ℝ,
      1 < c ∧ c ≤ 10 ∧ (fun x : ℝ => 10 ^ x)^[p] c = L ∧
      (∀ n, 1 < q n ∧ q n ≤ 10 ∧ (fun x : ℝ => 10 ^ x)^[p] (q n) = d (M + n)) ∧
      StrictMono q ∧ Tendsto q atTop (𝓝 c) := by
  classical
  let f : ℝ → ℝ := fun x => 10 ^ x
  have hf : StrictMono f := Real.strictMono_rpow_of_base_gt_one (by norm_num)
  have hc : Continuous f := continuous_const_rpow (by norm_num : (10 : ℝ) ≠ 0)
  have hdl (n : ℕ) : d n ≤ L := hd.monotone.ge_of_tendsto hdt n
  have hten : Real.exp (1 / Real.exp 1) < 10 := by
    have he : 1 / Real.exp 1 < 1 :=
      (div_lt_one (Real.exp_pos 1)).2 (Real.one_lt_exp_iff.mpr (by norm_num))
    have h := (Real.exp_lt_exp.mpr he).trans Real.exp_one_lt_three
    linarith
  -- when `L ≤ exp (1 / exp 1)`, take `p = 0` and `c = L`
  have hL1 : 1 < L := hlarge.trans_lt ((hd zero_lt_one).trans_le (hdl 1))
  obtain ⟨p, c, hcI, he⟩ : ∃ p : ℕ, ∃ c ∈ Set.Ioc (1 : ℝ) 10, f^[p] c = L := by
    by_cases hL : Real.exp (1 / Real.exp 1) < L
    · obtain ⟨p, c, hcI, hpc⟩ := exists_tetration_eq_iterate_rpow hL hten (n := 1) (by decide)
      exact ⟨p, c, hcI, by simpa only [Function.iterate_one, Real.rpow_one] using hpc.symm⟩
    · exact ⟨0, L, ⟨hL1, (not_lt.1 hL).trans hten.le⟩, rfl⟩
  have hfirst : f^[p] 1 < L := by
    rw [← he]
    exact hf.iterate p hcI.1
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hdt.eventually_const_lt hfirst)
  have hex (n : ℕ) : ∃ x ∈ Set.Icc (1 : ℝ) c, f^[p] x = d (M + n) := by
    apply intermediate_value_Icc hcI.1.le (hc.iterate p).continuousOn
    exact ⟨(hM (M + n) (by omega)).le, he.symm ▸ hdl (M + n)⟩
  choose q hq using hex
  have hqlo (n : ℕ) : 1 < q n := by
    apply (hf.iterate p).lt_iff_lt.mp
    rw [(hq n).2]
    exact hM (M + n) (by omega)
  have hqm : StrictMono q := by
    intro n m hnm
    apply (hf.iterate p).lt_iff_lt.mp
    rw [(hq n).2, (hq m).2]
    exact hd (Nat.add_lt_add_left hnm M)
  have hqt : Tendsto q atTop (𝓝 (⨆ n, q n)) :=
    tendsto_atTop_ciSup hqm.monotone ⟨c, by
      rintro x ⟨n, rfl⟩
      exact (hq n).1.2⟩
  have hs : Tendsto (fun n => d (M + n)) atTop (𝓝 L) := by
    simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat M).2 hdt
  have hsame : Tendsto (fun n => f^[p] (q n)) atTop (𝓝 L) := by
    simpa only [(hq _).2] using hs
  have hlim : (⨆ n, q n) = c :=
    (hf.iterate p).injective
      ((tendsto_nhds_unique ((hc.iterate p).tendsto _ |>.comp hqt) hsame).trans he.symm)
  rw [hlim] at hqt
  exact ⟨p, M, c, q, hcI.1, hcI.2, he,
    fun n => ⟨hqlo n, (hq n).1.2.trans hcI.2, (hq n).2⟩, hqm, hqt⟩

private theorem tower_seed_ratio_limit (a : ℕ → ℕ) (L : ℝ)
    (hstep : ∀ n, a (n + 1) = (a n).factorial)
    (hupper : ∀ n, (fun x : ℝ => 10 ^ x)^[n] L ≤
      (a n : ℝ) * Real.log (a n) / Real.log 10)
    (hlower : ∀ n, Real.logb 10 (a (n + 1)) ≤ (fun x : ℝ => 10 ^ x)^[n] L) :
    Tendsto (fun n : ℕ => (fun x : ℝ => 10 ^ x)^[n] L /
      ((a n : ℝ) * Real.log (a n))) atTop (𝓝 (1 / Real.log 10)) := by
  -- `a → ∞`: `n ≤ 10 ↑↑ (n + 1) L ≤ u (a (n + 1)) ≤ a (n + 1) ^ 2`
  have hten : 1 < Real.log 10 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have htow (n : ℕ) : (n : ℝ) ≤ (fun x : ℝ => 10 ^ x)^[n + 1] L := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Function.iterate_one]
      positivity
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hx : 0 ≤ (fun x : ℝ => 10 ^ x)^[n + 1] L := (Nat.cast_nonneg n).trans ih
      set x := (fun x : ℝ => 10 ^ x)^[n + 1] L
      have h1 : x * Real.log 10 + 1 ≤ (10 : ℝ) ^ x := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
        exact Real.add_one_le_exp _
      push_cast
      nlinarith
  have hsq (m : ℕ) : (m : ℝ) * Real.log m / Real.log 10 ≤ (m : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 := Real.log_le_self (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have h3 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    nlinarith
  have hat : Tendsto a atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b ^ 2 + 2, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := (htow k).trans ((hupper (k + 1)).trans (hsq _))
    have hk : ((b ^ 2 + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : b ^ 2 + 1 ≤ k)
    by_contra hlt
    push Not at hlt
    have : ((a (k + 1) : ℕ) : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by
      have : (a (k + 1) : ℝ) ≤ b := by exact_mod_cast hlt.le
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
    push_cast at hk
    linarith
  -- `2 ≤ a n`: `a n ≤ 1` would freeze the orbit at `1`
  have hone : ∀ n, a n ≤ 1 → ∀ m, a (n + m + 1) = 1 := by
    intro n hn m
    induction m with
    | zero => rw [Nat.add_zero, hstep]; exact Nat.factorial_eq_one.2 hn
    | succ m ih => rw [show n + (m + 1) + 1 = n + m + 1 + 1 by omega, hstep, ih]; rfl
  have ha (n : ℕ) : 2 ≤ a n := by
    by_contra h
    push Not at h
    obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp hat) 2
    have := hm (n + m + 1) (by omega)
    rw [hone n (by omega) m] at this
    omega
  have hpos (n : ℕ) : 0 < (a n : ℝ) * Real.log (a n) := by
    apply mul_pos
    · exact_mod_cast (by have h := ha n; omega : 0 < a n)
    · exact Real.log_pos (by exact_mod_cast (by have h := ha n; omega : 1 < a n))
  have hlo : Tendsto (fun n : ℕ => Real.logb 10 (a (n + 1)) /
      ((a n : ℝ) * Real.log (a n))) atTop (𝓝 (1 / Real.log 10)) := by
    convert (log_factorial_asymptotic.comp hat).div_const (Real.log 10) using 1
    ext n
    rw [hstep n, Real.logb]
    dsimp only [Function.comp_apply]
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · exact Eventually.of_forall fun n => div_le_div_of_nonneg_right (hlower n) (hpos n).le
  · apply Eventually.of_forall
    intro n
    apply (div_le_iff₀ (hpos n)).2
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, one_mul] using hupper n

@[expose] public section

/-- **Iterated factorials as base-$10$ power towers.** Let $k \ge 3$ be a natural number, let
$F_n(k)$ be the $n$-fold iterated factorial of $k$, viewed as a real number, and for a real
number $c$ and $m \ge 0$ let $E_m(10, c)$ be the $m$-fold iterate of $x \mapsto 10^x$ starting
at $c$. Then there are an integer $\ell$, a natural number $N > 0$, a sequence $(c_n)$ of real
numbers and a real number $L$ with the following properties: for every $n \ge N$ we have
$n + \ell \ge 0$, $1 < c_n \le 10$ and $F_n(k) = E_{n+\ell}(10, c_n)$; the sequence
$(c_n)_{n \ge N}$ is strictly increasing and converges to $L$; and
$E_{n+\ell}(10, L) / (F_n(k) \ln F_n(k)) \to 1 / \ln 10$ as $n \to \infty$.

The paper leaves the condition $n + \ell \ge 0$ implicit.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Theorem 5 (`jis-2025-25.2.8-thm-5`). -/
public theorem exists_iterate_factorial_eq_iterate_rpow_ten {k : ℕ} (hk : 3 ≤ k) :
    ∃ ℓ : ℤ, ∃ N : ℕ, 0 < N ∧ ∃ c : ℕ → ℝ, ∃ L : ℝ,
      (∀ n ≥ N, 0 ≤ (n : ℤ) + ℓ ∧ 1 < c n ∧ c n ≤ 10 ∧
        ((Nat.factorial^[n] k : ℕ) : ℝ) = (fun x : ℝ => 10 ^ x)^[((n : ℤ) + ℓ).toNat] (c n)) ∧
      StrictMonoOn c (Set.Ici N) ∧ Tendsto c atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => (fun x : ℝ => 10 ^ x)^[((n : ℤ) + ℓ).toNat] L /
          (((Nat.factorial^[n] k : ℕ) : ℝ) * Real.log ((Nat.factorial^[n] k : ℕ) : ℝ)))
        atTop (𝓝 (1 / Real.log 10))
    := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp factorial_tower_bounds
  let N := B + 10
  let a : ℕ → ℕ := fun n => Nat.factorial^[N + n] k
  have han (n : ℕ) : N ≤ a n := by
    have h := iterate_factorial_growth hk (N + n)
    dsimp only [a]
    omega
  have hBn (n : ℕ) : B ≤ a n := by
    have h := han n
    dsimp only [N] at h
    omega
  have hstep (n : ℕ) : a (n + 1) = (a n).factorial := by
    dsimp only [a]
    rw [show N + (n + 1) = (N + n) + 1 by omega, Function.iterate_succ_apply']
  obtain ⟨d, L, hd, hdm, hdt, hu, hl⟩ := exists_increasing_tower_seeds
    (fun n => (a n : ℝ))
    (fun n => by rw [hstep n]; exact (hB (a n) (hBn n)).1)
    (fun n => by rw [hstep n]; exact (hB (a n) (hBn n)).2.1)
  have hlarge : 10 ≤ d 0 := by
    apply le_trans _ (hd 0).1
    exact_mod_cast (by have h := han 0; dsimp only [N] at h; omega : 10 ≤ a 0)
  obtain ⟨p, M, c, q, _, _, hpc, hq, hqm, hqt⟩ :=
    normalize_tower_seeds d L hdm hdt (by linarith)
  have hratio := tower_seed_ratio_limit a L hstep hu hl
  refine ⟨(p : ℤ) - N, N + M, by dsimp only [N]; omega,
    fun n => q (n - (N + M)), c, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hnN : N ≤ n := by omega
    have hheight : ((n : ℤ) + ((p : ℤ) - N)).toNat = (n - N) + p := by omega
    refine ⟨by omega, (hq (n - (N + M))).1, (hq (n - (N + M))).2.1, ?_⟩
    rw [hheight, Function.iterate_add_apply, (hq (n - (N + M))).2.2,
      show M + (n - (N + M)) = n - N by omega, (hd (n - N)).2.2]
    dsimp only [a]
    rw [Nat.add_sub_of_le hnN]
  · intro n hn m hm hnm
    apply hqm
    simp only [Set.mem_Ici] at hn hm
    omega
  · apply (tendsto_add_atTop_iff_nat (N + M)).1
    simpa only [Nat.add_sub_cancel_right] using hqt
  · apply (tendsto_add_atTop_iff_nat N).1
    convert hratio using 1
    ext n
    have hheight : (((n + N : ℕ) : ℤ) + ((p : ℤ) - N)).toNat = n + p := by omega
    rw [hheight, Function.iterate_add_apply, hpc]
    dsimp only [a]
    rw [Nat.add_comm n N]

end

end MetaMathlibExt
