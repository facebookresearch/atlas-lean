/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.NumberTheory.LcmDenseSets
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense sets with controlled gcd defect

`MetaMathlibExt.exists_dense_set_controlled_defect` uses blocks of squarefree products.
Two primes above the start of a block give quadratic growth in its log-log width.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter

section Helpers

open Finset Real Topology
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

-- Convolution with the constant function counts each prime power once per multiple.
private lemma weighted (n : ℕ) (hn : 1 ≤ n) :
    |(∑ d ∈ Ioc 0 n, vonMangoldt d / (d : ℝ)) - log n| ≤ log 4 + 6 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (∑ d ∈ Ioc 0 n, vonMangoldt d * (n / d : ℕ)) = log n.factorial := by
    rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum, ArithmeticFunction.vonMangoldt_mul_zeta]
    simp only [ArithmeticFunction.log_apply]
    have heq : Ioc 0 n = Ico 1 (n + 1) := by ext; simp; omega
    rw [heq, ← prod_Ico_id_eq_factorial, Nat.cast_prod, log_prod]
    exact fun d hd => Nat.cast_ne_zero.mpr (by have := (mem_Ico.mp hd).1; omega)
  have hpsi : (∑ d ∈ Ioc 0 n, vonMangoldt d) ≤ (log 4 + 4) * n := by
    have h := Chebyshev.psi_le_const_mul_self hn'.le
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h
    exact le_trans (sum_le_sum_of_subset_of_nonneg
      (fun d hd => mem_Icc.mpr ⟨Nat.zero_le _, (mem_Ioc.mp hd).2⟩) (by intros; positivity)) h
  let A := ∑ d ∈ Ioc 0 n, vonMangoldt d / (d : ℝ)
  have hl : log n.factorial ≤ n * A := by
    unfold A
    rw [← he, mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [mul_div_left_comm]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg
  have hu : n * A ≤ log n.factorial + (log 4 + 4) * n := by
    refine le_trans ?_ (add_le_add le_rfl hpsi)
    unfold A
    rw [← he, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    have h := Nat.lt_floor_add_one ((n : ℝ) / d)
    rw [Nat.floor_div_eq_div] at h
    rw [mul_div_left_comm]
    nlinarith [mul_le_mul_of_nonneg_left h.le (vonMangoldt_nonneg (n := d))]
  have hlo : n * log (n : ℝ) - n ≤ log n.factorial := by
    have hp := log_nonneg (by linarith [pi_gt_three] : 1 ≤ 2 * π)
    linarith [Stirling.le_log_factorial_stirling (n := n) (by omega),
      log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]
  have hhi : log n.factorial ≤ n * log (n : ℝ) := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
  change |A - log n| ≤ _
  have hp := mul_nonneg hn'.le (log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hn' <;> linarith

-- The following partial summation argument is adapted from CalzadoTotientsFifthToHalf.
private lemma exists_abs_sum_log_prime_div_sub_log_le :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(∑ p ∈ n.primesLE, log p / (p : ℝ)) - log n| ≤ C := by
  let K := log 4 + 6
  have hS := vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod 1)
  simp only [vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq,
    Subsingleton.elim (_ : ZMod 1) 1, ite_true] at hS
  let r (n : ℕ) := (if n.Prime then 0 else vonMangoldt n) / (n : ℝ)
  have hr (n : ℕ) : 0 ≤ r n := by
    apply div_nonneg _ (Nat.cast_nonneg n)
    split_ifs <;> simp [vonMangoldt_nonneg]
  refine ⟨K + ∑' n, r n, fun n hn ↦ ?_⟩
  have h := weighted n hn
  have hsum : (∑ p ∈ n.primesLE, log p / (p : ℝ)) =
      (∑ p ∈ Ioc 0 n, vonMangoldt p / (p : ℝ)) - ∑ p ∈ Ioc 0 n, r p := by
    rw [Nat.primesLE_eq_filter_Ioc_zero, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> simp [r, hp, vonMangoldt_apply_prime]
  rw [hsum, sub_right_comm]
  exact (abs_sub _ _).trans (add_le_add h
    (by rw [abs_of_nonneg (sum_nonneg fun p _ ↦ hr p)]; exact hS.sum_le_tsum _ fun p _ ↦ hr p))

/-- Bounds for a logarithmic increment by its two endpoint slopes. -/
private lemma log_sub_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) * y⁻¹ ≤ log y - log x ∧ log y - log x ≤ (y - x) * x⁻¹ := by
  have hlo := one_sub_inv_le_log_of_pos (div_pos hy hx)
  have hhi := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', inv_div] at hlo
  rw [log_div hy.ne' hx.ne'] at hhi
  simpa only [← div_eq_mul_inv, sub_div, div_self hx.ne', div_self hy.ne'] using ⟨hlo, hhi⟩

/-- Discrete partial summation gives the convergent remainder in Mertens' second theorem. -/
private lemma exists_tendsto_sum_prime_recip_sub_loglog :
    ∃ C : ℝ, Tendsto (fun n : ℕ ↦ (∑ p ∈ n.primesLE, 1 / (p : ℝ)) - log (log n))
      atTop (𝓝 C) := by
  obtain ⟨K, hK⟩ := exists_abs_sum_log_prime_div_sub_log_le
  -- Clip the logarithm below two so that all inverse-log weights are defined and positive.
  let L (n : ℕ) := log (max (n : ℝ) 2)
  let w (n : ℕ) := (L n)⁻¹
  let a (n : ℕ) := if n.Prime then log n / (n : ℝ) else 0
  have hL (n : ℕ) : 0 < L n := log_pos (one_lt_two.trans_le (le_max_right _ _))
  have hLmono : Monotone L := fun m n hmn ↦ log_le_log (by positivity)
    (max_le_max (Nat.cast_le.mpr hmn) le_rfl)
  have hw : Antitone w := fun m n hmn ↦ inv_anti₀ (hL m) (hLmono hmn)
  have hw₀ : Tendsto (fun n : ℕ ↦ w (n + 1)) atTop (𝓝 0) := by
    apply Tendsto.inv_tendsto_atTop
    apply tendsto_log_atTop.comp
    exact tendsto_atTop_mono (fun n ↦ (Nat.cast_le.mpr (Nat.le_succ n)).trans (le_max_left _ _))
      tendsto_natCast_atTop_atTop
  have hsum (f : ℕ → ℝ) (hf : f 0 = 0) (n : ℕ) :
      (∑ i ∈ range n, f (i + 1)) = ∑ i ∈ range (n + 1), f i := by
    rw [sum_range_succ', hf, add_zero]
  have hdiff (n : ℕ) :
      ‖∑ i ∈ range n, (a (i + 1) - (L (i + 1) - L i))‖ ≤ max K 0 + L 0 := by
    rw [norm_eq_abs, sum_sub_distrib, sum_range_sub, hsum a (by simp [a])]
    rw [show (∑ i ∈ range (n + 1), a i) = ∑ p ∈ n.primesLE, log p / (p : ℝ) by
      rw [Nat.primesLE_eq_filter_range, sum_filter]]
    by_cases hn : 2 ≤ n
    · rw [show L n = log n from congrArg log (max_eq_left (by exact_mod_cast hn))]
      have heq : (∑ p ∈ n.primesLE, log p / (p : ℝ)) - (log n - L 0) =
          ((∑ p ∈ n.primesLE, log p / (p : ℝ)) - log n) + L 0 := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add ((hK n (by omega)).trans (le_max_left _ _))
        (by rw [abs_of_pos (hL 0)]))
    · have hempty : n.primesLE = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact hn ((Nat.two_le_of_mem_primesLE hp).trans (Nat.le_of_mem_primesLE hp))
      have hLn : L n = L 0 := by
        have hn₂ : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
        simp [L, max_eq_right hn₂]
      rw [hempty, sum_empty, hLn, sub_self, sub_zero, abs_zero]
      exact add_nonneg (le_max_right _ _) (hL 0).le
  have hw' : Antitone (fun i : ℕ ↦ w (i + 1)) :=
    hw.comp_monotone fun _ _ h ↦ Nat.succ_le_succ h
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    (hw'.cauchySeq_series_mul_of_tendsto_zero_of_bounded hw₀ hdiff)
  -- The inverse-log weighted increments differ from log-log increments by a summable series.
  let d (i : ℕ) := log (L (i + 1)) - log (L i) - w (i + 1) * (L (i + 1) - L i)
  have hd (i : ℕ) : 0 ≤ d i ∧ d i ≤ log 2 * (w i - w (i + 1)) := by
    have h := log_sub_bounds (hL i) (hL (i + 1))
    have hstep : L (i + 1) - L i ≤ log 2 := by
      have hle : max ((↑(i + 1) : ℝ)) 2 ≤ 2 * max (i : ℝ) 2 := by
        have h1 := le_max_left (i : ℝ) 2
        have h2 := le_max_right (i : ℝ) 2
        rw [Nat.cast_add, Nat.cast_one, max_le_iff]
        constructor <;> linarith
      have hlog := log_le_log (by positivity) hle
      rw [log_mul two_ne_zero (by positivity : max (i : ℝ) 2 ≠ 0)] at hlog
      dsimp [L]
      linarith
    refine ⟨sub_nonneg.mpr (by simpa only [w, mul_comm] using h.1), ?_⟩
    calc
      d i ≤ (L (i + 1) - L i) * (w i - w (i + 1)) := by
        rw [mul_sub, mul_comm _ (w (i + 1))]
        exact sub_le_sub_right h.2 _
      _ ≤ _ := mul_le_mul_of_nonneg_right hstep (sub_nonneg.mpr (hw (Nat.le_succ i)))
  have hd_sum : Summable d := by
    refine summable_of_sum_range_le (fun i ↦ (hd i).1) (c := log 2 * w 0) fun n ↦ ?_
    calc
      (∑ i ∈ range n, d i) ≤ ∑ i ∈ range n, log 2 * (w i - w (i + 1)) :=
        sum_le_sum fun i _ ↦ (hd i).2
      _ = log 2 * (w 0 - w n) := by rw [← mul_sum, sum_range_sub']
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (log_nonneg one_le_two)
        exact sub_le_self _ (inv_nonneg.mpr (hL n).le)
  have hterm (i : ℕ) :
      w i • (a i) = if i.Prime then 1 / (i : ℝ) else 0 := by
    by_cases hi : i.Prime
    · have h₂ : (2 : ℝ) ≤ i := by exact_mod_cast hi.two_le
      simp only [w, L, max_eq_left h₂, a, hi, ite_true, smul_eq_mul, ← mul_div_assoc,
        inv_mul_cancel₀ (log_pos (one_lt_two.trans_le h₂)).ne']
    · simp [a, hi]
  refine ⟨c - (∑' i, d i) - log (L 0),
    ((hc.sub hd_sum.hasSum.tendsto_sum_nat).sub_const _).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [← sum_sub_distrib]
  have htel : (∑ i ∈ range n, (log (L (i + 1)) - log (L i))) = log (L n) - log (L 0) :=
    sum_range_sub (log ∘ L) n
  have hstep (i : ℕ) : w (i + 1) • (a (i + 1) - (L (i + 1) - L i)) - d i =
      w (i + 1) • a (i + 1) - (log (L (i + 1)) - log (L i)) := by
    simp only [d, smul_eq_mul]
    ring
  simp_rw [hstep]
  rw [sum_sub_distrib, htel]
  simp_rw [hterm]
  rw [hsum (fun p : ℕ ↦ if p.Prime then (1 : ℝ) / p else 0) (by simp) n,
    ← sum_filter, ← Nat.primesLE_eq_filter_range]
  rw [show L n = log n from congrArg log (max_eq_left (by exact_mod_cast hn))]
  ring

/-- Rounding a real cutoff down changes its log-log term by an error tending to zero. -/
private lemma tendsto_loglog_sub_loglog_floor :
    Tendsto (fun x : ℝ ↦ log (log x) - log (log (⌊x⌋₊ : ℝ))) atTop (𝓝 0) := by
  have hcast : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hi : Tendsto (fun x : ℝ ↦ (log (⌊x⌋₊ : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_log_atTop.comp hcast).inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hi.const_mul (log 2)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hn : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (n := 2) (by simpa using hx)
    have h := log_le_log (by linarith : (0 : ℝ) < ⌊x⌋₊) (Nat.floor_le (by linarith : 0 ≤ x))
    exact sub_nonneg.mpr (log_le_log (log_pos (by linarith)) h)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hn : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (n := 2) (by simpa using hx)
    have hn₀ : (0 : ℝ) < ⌊x⌋₊ := by linarith
    have hle : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have hb := log_le_log (by linarith : 0 < x) hle
    rw [log_mul two_ne_zero hn₀.ne'] at hb
    have hlog : 0 < log (⌊x⌋₊ : ℝ) := log_pos (by linarith)
    exact (log_sub_bounds hlog (log_pos (by linarith))).2.trans
      (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hlog.le))

private noncomputable def primes : Set ℕ := {p | p.Prime}

private lemma mertens :
    ∃ M : ℝ, 2 ≤ M ∧ ∀ᶠ y : ℝ in atTop,
      |recipSumUpTo primes y - log (log y)| ≤ M := by
  obtain ⟨C, hC⟩ := exists_tendsto_sum_prime_recip_sub_loglog
  have h := (hC.comp (tendsto_nat_floor_atTop (α := ℝ))).sub tendsto_loglog_sub_loglog_floor
  refine ⟨|C| + 2, by linarith [abs_nonneg C], ?_⟩
  filter_upwards [h.abs.eventually (gt_mem_nhds (show |C - 0| < |C| + 2 by simp))] with y hy
  have he : naturalsInSetUpTo primes y = ⌊y⌋₊.primesLE := by
    classical
    apply Finset.ext
    intro p
    rw [naturalsInSetUpTo, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.one_le, h.1⟩, h.2⟩⟩
  rw [recipSumUpTo, he]
  dsimp only [Function.comp_apply] at hy
  rw [show ∀ a b c : ℝ, a - b - (c - b) = a - c by intros; ring] at hy
  exact hy.le

private lemma memCut {A : Set ℕ} {x : ℝ} {n : ℕ} (hx : 0 ≤ x) :
    n ∈ naturalsInSetUpTo A x ↔ 0 < n ∧ (n : ℝ) ≤ x ∧ n ∈ A := by
  classical simp [naturalsInSetUpTo, Nat.le_floor_iff hx, and_assoc, Nat.succ_le_iff]

private noncomputable def layer (P : Set ℕ) (x : ℝ) (j : ℕ) :=
  naturalsInSetUpTo (primeProductLayer P j) x

private lemma length_layer {P : Set ℕ} {j n : ℕ} (hn : n ∈ primeProductLayer P j) :
    n.primeFactorsList.length = j := by
  rw [← List.toFinset_card_of_nodup hn.1.nodup_primeFactorsList, Nat.toFinset_factors]
  exact hn.2.2

private lemma strip {P : Set ℕ} {x : ℝ} {j m p : ℕ} (hx : 0 ≤ x)
    (hm : m ∈ layer P x j) (hp : p.Prime) (hd : p ∣ m) :
    0 < j ∧ m / p ∈ layer P x (j - 1) := by
  obtain ⟨a, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hp.pos]
  obtain ⟨hpos, hle, h⟩ := (memCut hx).mp hm
  have ha := Nat.pos_of_mul_pos_left hpos
  have hs := h.1.of_mul_right
  have he := (Nat.perm_primeFactorsList_mul hp.ne_zero ha.ne').length_eq
  rw [length_layer h, List.length_append, Nat.primeFactorsList_prime hp,
    List.length_singleton] at he
  refine ⟨by omega, (memCut hx).mpr ⟨ha, le_trans ?_ hle, hs, ?_, ?_⟩⟩
  · exact_mod_cast Nat.le_mul_of_pos_left a hp.pos
  · exact fun q hq hqa => h.2.1 q hq (dvd_mul_of_dvd_right hqa p)
  · rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hs.nodup_primeFactorsList]
    omega

private noncomputable def mass (s : Finset ℕ) := ∑ m ∈ s, 1 / (m : ℝ)

private noncomputable def fee (n m : ℕ) : ℝ := ((n.gcd m : ℝ) - 1) / m

private lemma fee_pos (n m : ℕ) (hm : 0 < m) : 0 ≤ fee n m :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.gcd_pos_of_pos_right n hm)) (by positivity)

private lemma gcd_bound (n a b : ℕ) (hn : 0 < n) :
    (n.gcd (a * b) : ℝ) ≤ (n.gcd a : ℝ) * n.gcd b := by
  have hd : n.gcd (a * b) ∣ n.gcd a * n.gcd b := gcd_mul_dvd_mul_gcd n a b
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hn)
    (Nat.gcd_pos_of_pos_left _ hn)) hd

private lemma step_fee {P : Set ℕ} {x : ℝ} (hx : 0 ≤ x) (j n : ℕ) {p : ℕ}
    (hp : p.Prime) :
    ∑ m ∈ layer P x j, fee (p * n) m ≤ (∑ m ∈ layer P x j, fee n m) +
      if 0 < j then mass (layer P x (j - 1)) + ∑ m ∈ layer P x (j - 1), fee n m else 0 := by
  let s := layer P x j
  let t := s.filter (p ∣ ·)
  let f (a : ℕ) := 1 / (a : ℝ) + fee n a
  have hm (m : ℕ) (h : m ∈ s) := ((memCut hx).mp h).1
  calc
    _ ≤ ∑ m ∈ s, (fee n m + if p ∣ m then f (m / p) else 0) := by
      apply sum_le_sum
      intro m h
      split
      next hd =>
        obtain ⟨a, rfl⟩ := hd
        have ha := Nat.pos_of_mul_pos_left (hm _ h)
        have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
        have ha' : (0 : ℝ) < a := by exact_mod_cast ha
        apply le_add_of_nonneg_of_le (fee_pos _ _ (hm _ h))
        rw [Nat.mul_div_cancel_left _ hp.pos]
        unfold f fee
        rw [Nat.gcd_mul_left, Nat.cast_mul, Nat.cast_mul]
        field_simp
        linarith
      next hd =>
        have hb := gcd_bound m p n (hm m h)
        rw [Nat.gcd_comm m p, (hp.coprime_iff_not_dvd.mpr hd).gcd_eq_one, Nat.cast_one,
          one_mul, Nat.gcd_comm m n, Nat.gcd_comm m (p * n)] at hb
        rw [add_zero]
        exact div_le_div_of_nonneg_right (sub_le_sub_right hb _) (by positivity)
    _ = (∑ m ∈ s, fee n m) + ∑ m ∈ t, f (m / p) := by rw [sum_add_distrib, ← sum_filter]
    _ ≤ _ := by
      apply add_le_add le_rfl
      split
      next hj =>
        have hi : Set.InjOn (· / p) (t : Set ℕ) := by
          intro a ha b hb he
          exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
            ((congrArg (p * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
        rw [← sum_image hi, mass, ← sum_add_distrib]
        apply sum_le_sum_of_subset_of_nonneg
        · intro a ha
          obtain ⟨m, h, rfl⟩ := mem_image.mp ha
          exact (strip hx (mem_filter.mp h).1 hp (mem_filter.mp h).2).2
        · exact fun a ha _ => add_nonneg (by positivity) (fee_pos n a ((memCut hx).mp ha).1)
      next hj =>
        exact (sum_eq_zero fun m h =>
          (hj (strip hx (mem_filter.mp h).1 hp (mem_filter.mp h).2).1).elim).le

private noncomputable def term (S : ℝ) (j : ℕ) : ℝ := S ^ j / j.factorial

private lemma row {P : Set ℕ} {x S B t : ℝ} {k : ℕ}
    (hx : 0 ≤ x) (hS : 0 < S) (hB : 0 < B) (ht : 0 ≤ t) (hk : k ≤ t * S)
    (hu : ∀ j ≤ k, mass (layer P x j) ≤ B * term S j)
    {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ layer P x k, fee n m ≤ B * term S k * ((1 + t) ^ n.primeFactorsList.length - 1) := by
  suffices ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p) → ∀ j ≤ k,
      ∑ m ∈ layer P x j, fee l.prod m ≤ B * term S j * ((1 + t) ^ l.length - 1) by
    simpa [Nat.prod_primeFactorsList hn.ne'] using
      this n.primeFactorsList (fun _ h => Nat.prime_of_mem_primeFactorsList h) k le_rfl
  intro l
  induction l with
  | nil => simp [fee]
  | cons p l ih =>
    intro hl j hj
    have ih' := ih fun q h => hl q (by simp [h])
    rw [List.prod_cons, List.length_cons, pow_succ]
    refine (step_fee hx j l.prod (hl p (by simp))).trans ?_
    have hstep : (if 0 < j then mass (layer P x (j - 1)) +
        ∑ m ∈ layer P x (j - 1), fee l.prod m else 0) ≤
        B * term S j * t * (1 + t) ^ l.length := by
      cases j with
      | zero => simp only [lt_self_iff_false, ite_false]; unfold term; positivity
      | succ j =>
        simp only [Nat.succ_pos, ite_true, Nat.succ_sub_one]
        have hle : term S j ≤ term S (j + 1) * t := by
          have h : ((j + 1 : ℕ) : ℝ) ≤ t * S := (Nat.cast_le.mpr hj).trans hk
          rw [term, term, pow_succ, Nat.factorial_succ, Nat.cast_mul]
          field_simp
          simpa [mul_comm] using h
        refine (add_le_add (hu j (by omega)) (ih' j (by omega))).trans ?_
        calc
          _ = B * term S j * (1 + t) ^ l.length := by ring
          _ ≤ _ := by rw [mul_assoc B (term S (j + 1))]; gcongr
    exact (add_le_add (ih' j hj) hstep).trans (le_of_eq (by ring))

private def Bound (s : Finset ℕ) (n : ℕ) (W u : ℝ) : Prop :=
  mass s ≤ W ∧ ∑ m ∈ s, fee n m ≤ W * (exp u - 1)

private lemma mass_nn (s : Finset ℕ) : 0 ≤ mass s := by unfold mass; positivity

private lemma Bound.enlarge {s : Finset ℕ} {n : ℕ} {W V u : ℝ}
    (h : Bound s n W u) (hW : W ≤ V) (hu : 0 ≤ u) : Bound s n V u :=
  ⟨h.1.trans hW, h.2.trans (mul_le_mul_of_nonneg_right hW
    (sub_nonneg.mpr (one_le_exp_iff.mpr hu)))⟩

private lemma Bound.sub {s t : Finset ℕ} {n : ℕ} {W u : ℝ}
    (h : Bound t n W u) (hst : s ⊆ t) (ht : ∀ m ∈ t, 0 < m) : Bound s n W u :=
  ⟨(sum_le_sum_of_subset_of_nonneg hst (by intros; positivity)).trans h.1,
    (sum_le_sum_of_subset_of_nonneg hst fun m hm _ => fee_pos n m (ht _ hm)).trans h.2⟩

private def big (y : ℝ) : Set ℕ := {p | Nat.Prime p ∧ y < p}

private lemma cop {y : ℝ} {a b : ℕ} (ha : 0 < a) (hay : (a : ℝ) ≤ y)
    (hb : b ∈ primeProductLayer (big y) 2) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  exact (hb.2.1 p hp hpb).2.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd ha hpa)).trans hay)

private noncomputable def box (y z : ℝ) (j : ℕ) :=
  ((layer primes y j) ×ˢ (layer (big y) z 2)).image (fun p => p.1 * p.2)

private lemma box_sum {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (j : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ box y z j, f m =
      ∑ a ∈ layer primes y j, ∑ b ∈ layer (big y) z 2, f (a * b) := by
  unfold box
  rw [sum_image, sum_product]
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  obtain ⟨ha₀, hay, _⟩ := (memCut hy).mp ha
  obtain ⟨hc₀, hcy, _⟩ := (memCut hy).mp hc
  change a * b = c * d at he
  have hac : a ∣ c := (cop ha₀ hay ((memCut hz).mp hd).2.2).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right a b)
  have hca : c ∣ a := (cop hc₀ hcy ((memCut hz).mp hb).2.2).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right c d)
  have := Nat.dvd_antisymm hac hca
  subst c
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha₀ he)

private lemma box_mass {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (j : ℕ) :
    mass (box y z j) = mass (layer primes y j) * mass (layer (big y) z 2) := by
  unfold mass
  rw [box_sum hy hz, sum_mul]
  simp [mul_sum, mul_comm]

private lemma box_pos {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) {j m : ℕ}
    (hm : m ∈ box y z j) : 0 < m := by
  obtain ⟨⟨a,b⟩, h, rfl⟩ := mem_image.mp hm
  obtain ⟨ha,hb⟩ := mem_product.mp h
  exact Nat.mul_pos ((memCut hy).mp ha).1 ((memCut hz).mp hb).1

private lemma box_bound {y z W V u v : ℝ} {n j : ℕ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hn : 0 < n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : Bound (layer primes y j) n W u) (g : Bound (layer (big y) z 2) n V v) :
    Bound (box y z j) n (W * V) (u + v) := by
  have hw := (mass_nn _).trans h.1
  have hv' := (mass_nn _).trans g.1
  refine ⟨by rw [box_mass hy hz]; exact mul_le_mul h.1 g.1 (mass_nn _) hw, ?_⟩
  have he := sub_nonneg.mpr (one_le_exp_iff.mpr hu)
  have hf := sub_nonneg.mpr (one_le_exp_iff.mpr hv)
  rw [box_sum hy hz]
  let s := layer primes y j
  let t := layer (big y) z 2
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ t, (fee n a * (1 / (b : ℝ)) +
        (1 / (a : ℝ)) * fee n b + fee n a * fee n b) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      unfold fee
      rw [Nat.cast_mul]
      refine (div_le_div_of_nonneg_right (sub_le_sub_right (gcd_bound n a b hn) 1)
        (by positivity)).trans (le_of_eq ?_)
      ring
    _ = (∑ a ∈ s, fee n a) * mass t + mass s * (∑ b ∈ t, fee n b) +
        (∑ a ∈ s, fee n a) * (∑ b ∈ t, fee n b) := by
      simp only [mass, sum_add_distrib, ← mul_sum, ← sum_mul]
    _ ≤ W * (exp u - 1) * V + W * (V * (exp v - 1)) +
        W * (exp u - 1) * (V * (exp v - 1)) := by
      have ht : 0 ≤ ∑ b ∈ t, fee n b :=
        sum_nonneg fun b hb => fee_pos n b ((memCut hz).mp hb).1
      exact add_le_add (add_le_add (mul_le_mul h.2 g.1 (mass_nn _) (by positivity))
        (mul_le_mul h.1 g.2 ht hw)) (mul_le_mul h.2 g.2 ht (by positivity))
    _ = _ := by rw [exp_add]; ring

private structure LayerEst (c B : ℝ) : Prop where
  cpos : 0 < c
  bpos : 0 < B
  est : ∀ (P : Set ℕ) (x : ℝ) (k : ℕ), (∀ p ∈ P, Nat.Prime p) → 1 ≤ x →
    (k : ℝ) ≤ c * recipSumUpTo P x →
      term (recipSumUpTo P x) k / B ≤ mass (layer P x k) ∧
      mass (layer P x k) ≤ B * term (recipSumUpTo P x) k

private lemma LayerEst.bound {c B x t u : ℝ} {P : Set ℕ} {n k : ℕ} (H : LayerEst c B)
    (hp : ∀ p ∈ P, Nat.Prime p) (hx : 1 ≤ x) (hs : 0 < recipSumUpTo P x)
    (hk : (k : ℝ) ≤ c * recipSumUpTo P x) (hn : 0 < n)
    (ht : 0 ≤ t) (hkt : (k : ℝ) ≤ t * recipSumUpTo P x)
    (hu : t * n.primeFactorsList.length ≤ u) :
    Bound (layer P x k) n (B * term (recipSumUpTo P x) k) u := by
  have h j (hj : j ≤ k) := (H.est P x j hp hx ((Nat.cast_le.mpr hj).trans hk)).2
  refine ⟨h k le_rfl, (row (by linarith) hs H.bpos ht hkt h hn).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ ((mass_nn _).trans (h k le_rfl))
  apply sub_le_sub <;> [skip; exact le_rfl]
  calc
    _ ≤ exp t ^ n.primeFactorsList.length := by
      gcongr
      linarith [add_one_le_exp t]
    _ ≤ exp u := by rw [← exp_nat_mul, mul_comm]; exact exp_le_exp.mpr hu

private noncomputable def Y (r : ℝ) := exp (exp r)

private lemma Y_one (r : ℝ) : 1 ≤ Y r := one_le_exp_iff.mpr (exp_pos r).le

private lemma Y_pos (r : ℝ) : 0 < Y r := exp_pos _

private lemma Y_mono : StrictMono Y := fun _ _ h => exp_lt_exp.mpr (exp_lt_exp.mpr h)

private lemma Y_shift (r : ℝ) : Y (r - 1) * Y (r - 1) ≤ Y r := by
  unfold Y
  rw [← exp_add, exp_le_exp, ← two_mul, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
  nlinarith [add_one_le_exp 1, exp_pos r]

private lemma big_sum {r s : ℝ} (hrs : r ≤ s) :
    recipSumUpTo (big (Y r)) (Y s) =
      recipSumUpTo primes (Y s) - recipSumUpTo primes (Y r) := by
  classical
  have he : naturalsInSetUpTo (big (Y r)) (Y s) =
      naturalsInSetUpTo primes (Y s) \ naturalsInSetUpTo primes (Y r) := by
    ext p
    rw [Finset.mem_sdiff, memCut (Y_pos _).le, memCut (Y_pos _).le, memCut (Y_pos _).le]
    constructor
    · rintro ⟨h, h', hp, hlt⟩
      exact ⟨⟨h, h', hp⟩, fun h => hlt.not_ge h.2.1⟩
    · rintro ⟨⟨h, h', hp⟩, hn⟩
      exact ⟨h, h', hp, lt_of_not_ge fun hle => hn ⟨h, hle, hp⟩⟩
  unfold recipSumUpTo
  rw [he, eq_sub_iff_add_eq, sum_sdiff]
  intro p h
  obtain ⟨ha,hb,hc⟩ := (memCut (Y_pos _).le).mp h
  exact (memCut (Y_pos _).le).mpr ⟨ha, hb.trans (Y_mono.monotone hrs), hc⟩

private lemma term_le {S R u : ℝ} {k : ℕ} (hs : 0 ≤ S) (hr : 0 < R)
    (h : (k : ℝ) * (S - R) ≤ u * R) : term S k ≤ exp u * term R k := by
  unfold term
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← div_le_iff₀ (pow_pos hr k), ← div_pow]
  calc
    _ ≤ exp ((S - R) / R) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      have he := add_one_le_exp ((S - R) / R)
      exact (show S / R = (S - R) / R + 1 by field_simp; ring).le.trans he
    _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp, ← mul_div_assoc, div_le_iff₀ hr]; exact h

private noncomputable def R (a : ℝ) (k : ℕ) := (k : ℝ) ^ 2 / a

private noncomputable def D (a : ℝ) (k : ℕ) := (k : ℝ) / a

private noncomputable def base (a : ℝ) (k : ℕ) := term (R a k) k

private lemma R_eq (a : ℝ) (k : ℕ) : R a k = k * D a k := by unfold R D; ring

private lemma R_mono {a : ℝ} (ha : 0 < a) : StrictMono (R a) := by
  intro i j hij
  unfold R
  gcongr

private lemma widths {a : ℝ} {k : ℕ} (ha : 0 < a) (hk : 1 ≤ k) :
    2 * D a k ≤ R a (k + 1) - R a k ∧ R a (k + 1) - R a k ≤ 3 * D a k := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold R D
  push_cast
  constructor <;> field_simp <;> linarith

private lemma base_eq {a : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    base a k = D a k * term (R a k) (k - 1) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [base, term, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  rw [R_eq]
  field_simp

private lemma base_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < base a k := by
  cases k with
  | zero => simp [base, term]
  | succ k => unfold base term R; positivity

private lemma base_step {a : ℝ} {k : ℕ} (ha : 0 < a) (hk : 1 ≤ k) :
    D a k * base a k ≤ base a (k + 1) ∧
    base a (k + 1) ≤ 2 * exp 3 * D a k * base a k := by
  have hr : 0 < R a k := by unfold R; positivity
  have hd : 0 < D a k := by unfold D; positivity
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : D a k ≤ D a (k + 1) ∧ D a (k + 1) ≤ 2 * D a k := by
    unfold D
    push_cast
    constructor <;> field_simp <;> linarith
  rw [base_eq (Nat.succ_pos k), Nat.succ_sub_one]
  constructor
  · apply mul_le_mul hd'.1 _ (base_pos ha k).le (hd.trans_le hd'.1).le
    unfold base term
    have := R_mono ha (Nat.lt_succ_self k)
    gcongr
  · have ht : term (R a (k + 1)) k ≤ exp 3 * base a k := by
      apply term_le (hr.le.trans (R_mono ha (Nat.lt_succ_self k)).le) hr
      rw [R_eq a k]
      have hw := (widths ha hk).2
      rw [R_eq a k] at hw
      nlinarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) k)]
    refine (mul_le_mul hd'.2 ht (by unfold term R; positivity) (by positivity)).trans
      (le_of_eq (by ring))

private structure Good (a c T : ℝ) (k : ℕ) : Prop where
  ha : 0 < a
  hc : 0 < c
  hT : 2 ≤ T
  hcT : 8 ≤ c * T
  haT : 16 ≤ a * T
  hk : 1 ≤ k
  hd : T ^ 2 ≤ D a k
  hm : ∀ s ≥ R a k, |recipSumUpTo primes (Y s) - s| ≤ T / 8

variable {a c T B : ℝ} {k : ℕ}

private lemma good_eventually (ha : 0 < a) (hc : 0 < c) :
    ∃ T : ℝ, ∃ N : ℕ, ∀ k ≥ N, Good a c T k := by
  obtain ⟨M, hM, hm⟩ := mertens
  let T := 8 * M + 8 / c + 16 / a
  have ht : 8 * M ≤ T := by
    unfold T
    linarith [show 0 < 8 / c by positivity, show 0 < 16 / a by positivity]
  have hT : 2 ≤ T := by linarith
  have hcT : 8 ≤ c * T := by
    rw [mul_comm, ← div_le_iff₀ hc]
    unfold T
    linarith [show 0 < 16 / a by positivity]
  have haT : 16 ≤ a * T := by
    rw [mul_comm, ← div_le_iff₀ ha]
    unfold T
    linarith [show 0 < 8 / c by positivity]
  have hy : Tendsto Y atTop atTop := tendsto_exp_atTop.comp tendsto_exp_atTop
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hy.eventually hm)
  have hd : Tendsto (D a) atTop atTop := tendsto_natCast_atTop_atTop.atTop_div_const ha
  refine ⟨T, eventually_atTop.1 ?_⟩
  filter_upwards [eventually_ge_atTop 1, hd.eventually (eventually_ge_atTop (T ^ 2)),
    hd.eventually (eventually_ge_atTop L)] with k hk hD hl
  refine ⟨ha, hc, hT, hcT, haT, hk, hD, ?_⟩
  intro s hs
  have h : D a k ≤ R a k := by
    rw [R_eq]
    exact le_mul_of_one_le_left ((sq_nonneg T).trans hD) (by exact_mod_cast hk)
  have h' := hL s (hl.trans (h.trans hs))
  simp only [Y, log_exp] at h' ⊢
  linarith

private lemma Good.large (g : Good a c T k) : 2 * T ≤ D a k := by
  nlinarith [g.hT, g.hd]

private lemma Good.core (g : Good a c T k) :
    let S := recipSumUpTo primes (Y (R a k))
    let j := k - 1
    0 < S ∧ (j : ℝ) ≤ c * S ∧ (j : ℝ) ≤ 2 / D a k * S ∧
    term S j ≤ exp 1 * term (R a k) j ∧ term (R a k) j ≤ exp 1 * term S j := by
  intro S j
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast g.hk
  have hj : (j : ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
  have ht := g.hT
  have hd := g.large
  have hr : 2 * T ≤ R a k := by
    rw [R_eq]
    exact hd.trans (le_mul_of_one_le_left (by linarith) hk)
  have he : |S - R a k| ≤ T / 8 := g.hm _ le_rfl
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have hs : 0 < S := by linarith
  have hjt : (j : ℝ) * T ≤ R a k / 2 := by
    rw [R_eq]
    nlinarith [mul_le_mul_of_nonneg_right hj (show 0 ≤ T by linarith),
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) k)]
  refine ⟨hs, ?_, ?_, term_le hs.le (by linarith) ?_, term_le (by linarith) hs ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left g.hcT (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_left (show j * T ≤ S by linarith) g.hc.le]
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < D a k)]
    have := mul_le_mul_of_nonneg_right hj (show 0 ≤ D a k by linarith)
    rw [← R_eq] at this
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) j)]
  · nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) j)]

private lemma Good.tail (g : Good a c T k) {s : ℝ} (hs : R a k + T / 2 ≤ s) :
    let S := recipSumUpTo (big (Y (R a k))) (Y s)
    T / 4 ≤ S ∧ 2 ≤ c * S ∧ 2 ≤ a / 2 * S ∧
      s - R a k - T / 4 ≤ S ∧ S ≤ s - R a k + T / 4 := by
  intro S
  have ht := g.hT
  have h : R a k ≤ s := by linarith
  have e : S = _ := big_sum h
  obtain ⟨hl,hu⟩ := abs_le.mp (g.hm s h)
  obtain ⟨hl',hu'⟩ := abs_le.mp (g.hm _ le_rfl)
  have hb : T / 4 ≤ S := by linarith
  refine ⟨hb, ?_, ?_, by linarith, by linarith⟩
  · nlinarith [g.hcT, mul_le_mul_of_nonneg_left hb g.hc.le]
  · nlinarith [g.haT, mul_le_mul_of_nonneg_left hb g.ha.le]

private lemma core_bound (g : Good a c T k) (H : LayerEst c B) {n : ℕ}
    (hn : 0 < n) (hlen : n.primeFactorsList.length ≤ k + 1) :
    Bound (layer primes (Y (R a k)) (k - 1)) n (B * (exp 1 * term (R a k) (k - 1))) (4 * a) := by
  obtain ⟨hs,hk,hkt,hu,_⟩ := g.core
  have ha := g.ha
  have hd : 0 < D a k := by linarith [g.large, g.hT]
  have hl : (n.primeFactorsList.length : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hlen
  have he : 2 / D a k * n.primeFactorsList.length ≤ 4 * a := by
    have h : (1 : ℝ) ≤ k := by exact_mod_cast g.hk
    rw [div_mul_eq_mul_div, div_le_iff₀ hd, D]
    field_simp
    linarith
  exact (H.bound (fun _ h => h) (Y_one _) hs hk hn (by positivity) hkt he).enlarge
    (mul_le_mul_of_nonneg_left hu H.bpos.le) (by positivity)

private lemma tail_bound (g : Good a c T k) (H : LayerEst c B) {s : ℝ}
    (hs : R a k + T / 2 ≤ s) {n b d : ℕ}
    (hn : n = d * b) (hd : 0 < d) (hdy : (d : ℝ) ≤ Y (R a k))
    (hb : 0 < b) (hl : b.primeFactorsList.length ≤ 2) :
    Bound (layer (big (Y (R a k))) (Y s) 2) n
      (B * term (recipSumUpTo (big (Y (R a k))) (Y s)) 2) a := by
  obtain ⟨ht,hc,ha,_⟩ := g.tail hs
  have h := g.ha
  have hle : a / 2 * b.primeFactorsList.length ≤ a := by
    have : (b.primeFactorsList.length : ℝ) ≤ 2 := by exact_mod_cast hl
    nlinarith
  have he := H.bound (P := big (Y (R a k))) (k := 2) (fun _ hp => hp.1) (Y_one s)
    (by linarith [g.hT]) (by simpa using hc) hb (by positivity) (by simpa using ha) hle
  refine ⟨he.1, le_trans (sum_le_sum ?_) he.2⟩
  intro m hm
  obtain ⟨hm₀,_,hm'⟩ := (memCut (Y_pos s).le).mp hm
  have hcop := cop hd hdy hm'
  have hg := gcd_bound m d b hm₀
  rw [Nat.gcd_comm m d, hcop.gcd_eq_one, Nat.cast_one, one_mul, Nat.gcd_comm m b,
    Nat.gcd_comm m (d * b), ← hn] at hg
  exact div_le_div_of_nonneg_right (sub_le_sub_right hg _) (by positivity)

private def dense (a : ℝ) (N : ℕ) : Set ℕ :=
  {m | ∃ i ≥ N, Y (R a i) < m ∧ (m : ℝ) ≤ Y (R a (i + 1)) ∧
    m ∈ box (Y (R a i)) (Y (R a (i + 1))) (i - 1)}

private noncomputable def cut (a : ℝ) (N : ℕ) (t : ℝ) :=
  naturalsInSetUpTo (dense a N) (Y t)

private lemma cut_mono {N : ℕ} {r s : ℝ} (h : r ≤ s) : cut a N r ⊆ cut a N s := by
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := (memCut (Y_pos _).le).mp hm
  exact (memCut (Y_pos _).le).mpr ⟨h₁,h₂.trans (Y_mono.monotone h),h₃⟩

private lemma in_block {N n : ℕ} {t : ℝ} (ha : 0 < a) (ht : t ≤ R a (k + 1))
    (hn : n ∈ cut a N t) (hN : 1 ≤ N) :
    n.primeFactorsList.length ≤ k + 1 ∧
    ∃ d b : ℕ, n = d * b ∧ 0 < d ∧ (d : ℝ) ≤ Y (R a k) ∧ 0 < b ∧
      b.primeFactorsList.length ≤ 2 := by
  obtain ⟨hpos,hle,i,hNi,hlo,hup,hm⟩ := (memCut (Y_pos t).le).mp hn
  have hi : i ≤ k := Nat.le_of_lt_succ ((R_mono ha).lt_iff_lt.mp
    ((Y_mono.lt_iff_lt.mp (hlo.trans_le hle)).trans_le ht))
  obtain ⟨⟨d,b⟩,h,rfl⟩ := mem_image.mp hm
  obtain ⟨hd,hb⟩ := mem_product.mp h
  obtain ⟨hd₀,hdy,hD⟩ := (memCut (Y_pos _).le).mp hd
  obtain ⟨hb₀,_,hB⟩ := (memCut (Y_pos _).le).mp hb
  refine ⟨?_,d,b,rfl,hd₀,hdy.trans (Y_mono.monotone ((R_mono ha).monotone hi)),hb₀,
    (length_layer hB).le⟩
  change (d * b).primeFactorsList.length ≤ k + 1
  rw [(Nat.perm_primeFactorsList_mul hd₀.ne' hb₀.ne').length_eq, List.length_append,
    length_layer hD, length_layer hB]
  omega

private lemma cover {N : ℕ} {t : ℝ} (ha : 0 < a) (ht : t ≤ R a (k + 1))
    (hT : 0 ≤ T) :
    cut a N t \ cut a N (R a k) ⊆ box (Y (R a k)) (Y (t + T)) (k - 1) := by
  intro m hm
  obtain ⟨htm,hn⟩ := Finset.mem_sdiff.mp hm
  obtain ⟨hpos,hle,hA⟩ := (memCut (Y_pos t).le).mp htm
  have hgt : Y (R a k) < m :=
    lt_of_not_ge fun h => hn ((memCut (Y_pos _).le).mpr ⟨hpos,h,hA⟩)
  obtain ⟨i,_,hlo,hup,hb⟩ := hA
  have hi : i < k + 1 := (R_mono ha).lt_iff_lt.mp
    ((Y_mono.lt_iff_lt.mp (hlo.trans_le hle)).trans_le ht)
  have hi' := (R_mono ha).lt_iff_lt.mp (Y_mono.lt_iff_lt.mp (hgt.trans_le hup))
  obtain rfl : i = k := by omega
  obtain ⟨⟨d,b⟩,h,rfl⟩ := mem_image.mp hb
  obtain ⟨hd,hb⟩ := mem_product.mp h
  obtain ⟨hb₀,_,hB⟩ := (memCut (Y_pos _).le).mp hb
  refine mem_image.mpr ⟨(d,b), mem_product.mpr ⟨hd,(memCut (Y_pos _).le).mpr
    ⟨hb₀,?_,hB⟩⟩,rfl⟩
  exact (Nat.cast_le.mpr (Nat.le_mul_of_pos_left b ((memCut (Y_pos _).le).mp hd).1)).trans
    (hle.trans (Y_mono.monotone (le_add_of_nonneg_right hT)))

private lemma contained {N : ℕ} {t : ℝ} (hk : N ≤ k) (ht : t ≤ R a (k + 1))
    (hr : R a k ≤ t - 1) :
    box (Y (R a k)) (Y (t - 1)) (k - 1) ⊆ cut a N t := by
  intro m hm
  obtain ⟨⟨d,b⟩,h,rfl⟩ := mem_image.mp hm
  obtain ⟨hd,hb⟩ := mem_product.mp h
  obtain ⟨hd₀,hdy,_⟩ := (memCut (Y_pos _).le).mp hd
  obtain ⟨hb₀,hby,hB⟩ := (memCut (Y_pos _).le).mp hb
  have hle : ((d * b : ℕ) : ℝ) ≤ Y t := by
    rw [Nat.cast_mul]
    exact (mul_le_mul (hdy.trans (Y_mono.monotone hr)) hby (by positivity)
      (Y_pos _).le).trans (Y_shift t)
  refine (memCut (Y_pos t).le).mpr ⟨Nat.mul_pos hd₀ hb₀,hle,k,hk,?_,
    hle.trans (Y_mono.monotone ht),mem_image.mpr ⟨(d,b),mem_product.mpr
      ⟨hd,(memCut (Y_pos _).le).mpr ⟨hb₀,hby.trans (Y_mono.monotone (by linarith)),hB⟩⟩,rfl⟩⟩
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < b.primeFactors.card by rw [hB.2.2]; decide)
  obtain ⟨hp',hdvd,_⟩ := Nat.mem_primeFactors.mp hp
  exact (hB.2.1 p hp' hdvd).2.trans_le (Nat.cast_le.mpr
    (Nat.le_of_dvd (Nat.mul_pos hd₀ hb₀) (dvd_mul_of_dvd_right hdvd d)))

private noncomputable def E (a : ℝ) := exp (4 * a + a) - 1

private lemma E_pos (ha : 0 < a) : 0 < E a :=
  sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))

private noncomputable def charge (a : ℝ) (n m : ℕ) :=
  1 / (m : ℝ) + (if n ≤ m then fee n m else 0) / E a

private lemma charge_nn (ha : 0 < a) (n m : ℕ) (hm : 0 < m) : 0 ≤ charge a n m := by
  have := fee_pos n m hm
  have := E_pos ha
  unfold charge
  split <;> positivity

private noncomputable def U (B : ℝ) := 8 * B ^ 2 * exp 1

private lemma U_pos (H : LayerEst c B) : 0 < U B := by
  have := H.bpos
  unfold U
  positivity

private lemma block_upper (g : Good a c T k) (H : LayerEst c B) {N n : ℕ} {t : ℝ}
    (hN : 1 ≤ N) (hn : n ∈ dense a N) (hr : R a k ≤ t) (ht : t ≤ R a (k + 1)) :
    ∑ m ∈ cut a N t \ cut a N (R a k), charge a n m ≤
      U B * (D a k + (t - R a k) ^ 2) * term (R a k) (k - 1) := by
  let s := t + T
  let y := Y (R a k)
  let S := recipSumUpTo (big y) (Y s)
  let F := term (R a k) (k - 1)
  let W := B * (exp 1 * F) * (B * term S 2)
  have hs : R a k + T / 2 ≤ s := by unfold s; linarith [g.hT]
  have ha := g.ha
  have hE := E_pos ha
  have hb : 0 < B := H.bpos
  have hF : 0 ≤ F := by unfold F term R; positivity
  have hT := g.hT
  have hS : S ≤ s - R a k + T / 4 := (g.tail hs).2.2.2.2
  have hS₀ : T / 4 ≤ S := (g.tail hs).1
  have hw : W + W ≤ U B * (D a k + (t - R a k) ^ 2) * F := by
    have hs₂ : S ^ 2 ≤ 8 * (D a k + (t - R a k) ^ 2) := by
      have hle : S ≤ t - R a k + 2 * T := by unfold s at hS; linarith
      nlinarith [g.hd, sq_nonneg (t - R a k - 2 * T),
        sq_le_sq' (by linarith : -(t - R a k + 2 * T) ≤ S) hle]
    have he : term S 2 = S ^ 2 / 2 := by norm_num [term, Nat.factorial]
    unfold W U
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hs₂ (show 0 ≤ B ^ 2 * exp 1 * F by positivity)]
  let q := if (n : ℝ) ≤ Y t then n else 1
  have hq : 0 < q ∧ q.primeFactorsList.length ≤ k + 1 ∧
      ∃ d b : ℕ, q = d * b ∧ 0 < d ∧ (d : ℝ) ≤ y ∧ 0 < b ∧
      b.primeFactorsList.length ≤ 2 := by
    unfold q
    split
    next h =>
      have hn₀ : 0 < n := Nat.cast_pos.mp (by
        obtain ⟨i,_,hi,_⟩ := hn
        exact (Y_pos _).trans hi)
      refine ⟨hn₀, ?_⟩
      exact in_block (N := N) ha ht ((memCut (Y_pos _).le).mpr ⟨hn₀,h,hn⟩) hN
    next => exact ⟨by decide, by simp,1,1,rfl,by decide,by simpa [y] using Y_one (R a k),
      by decide,by simp⟩
  obtain ⟨hq₀,hl,d,b,hdb,hd,hdy,hb₀,hbl⟩ := hq
  have Hq := box_bound (Y_pos _).le (Y_pos _).le hq₀ (by positivity) ha.le
    (core_bound g H hq₀ hl) (tail_bound g H hs hdb hd hdy hb₀ hbl)
  have hsub := Hq.sub (cover (N := N) ha ht (show 0 ≤ T by linarith))
    (fun _ h => box_pos (Y_pos _).le (Y_pos _).le h)
  rw [show (∑ m ∈ cut a N t \ cut a N (R a k), charge a n m) =
      mass (cut a N t \ cut a N (R a k)) +
      (∑ m ∈ cut a N t \ cut a N (R a k), if n ≤ m then fee n m else 0) / E a by
        simp only [charge, mass, sum_add_distrib, sum_div]]
  refine (add_le_add hsub.1 (show _ ≤ W from (div_le_iff₀ hE).mpr ?_)).trans hw
  refine le_trans (sum_le_sum ?_) hsub.2
  intro m hm
  obtain ⟨hm₀,hmle,_⟩ := (memCut (Y_pos _).le).mp (Finset.mem_sdiff.mp hm).1
  split
  next h => simp [q, (Nat.cast_le.mpr h).trans hmle]
  next => exact fee_pos _ _ hm₀

private lemma mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

private noncomputable def scale (a : ℝ) (k : ℕ) (t : ℝ) :=
  (D a k + (t - R a k) ^ 2) * term (R a k) (k - 1)

private lemma block_lower (g : Good a c T k) (H : LayerEst c B) {N : ℕ} {t : ℝ}
    (hk : N ≤ k) (ht : t ≤ R a (k + 1)) (hw : 2 * T ≤ t - R a k) :
    (t - R a k) ^ 2 * term (R a k) (k - 1) ≤ U B * mass (cut a N t) := by
  have hT := g.hT
  have hB := H.bpos
  have h := mass_mono (contained hk ht (by linarith))
  rw [box_mass (Y_pos _).le (Y_pos _).le] at h
  obtain ⟨hs,hk',_,_,he⟩ := g.core
  have hc := (H.est primes _ _ (fun _ h => h) (Y_one _) hk').1
  have hc' := he.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hB).mp hc) (exp_pos 1).le)
  obtain ⟨hS,hcS,_,hl,_⟩ := g.tail (s := t - 1) (by linarith)
  let S := recipSumUpTo (big (Y (R a k))) (Y (t - 1))
  have hS' : (t - R a k) / 2 ≤ S := by unfold S; linarith
  have hd := (div_le_iff₀ hB).mp
    (H.est (big (Y (R a k))) (Y (t - 1)) 2 (fun _ hp => hp.1)
      (Y_one _) (by simpa using hcS)).1
  have hh : (t - R a k) ^ 2 ≤ 8 * (mass (layer (big (Y (R a k))) (Y (t - 1)) 2) * B) := by
    rw [show term S 2 = S ^ 2 / 2 by norm_num [term, Nat.factorial]] at hd
    nlinarith [sq_le_sq' (by linarith : -S ≤ (t - R a k) / 2) hS']
  have ha := g.ha
  have hh' := mul_le_mul hh hc' (by unfold term R; positivity)
    (mul_nonneg (by norm_num) (mul_nonneg (mass_nn _) hB.le))
  apply hh'.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h (U_pos H).le)
  unfold U
  exact le_of_eq (by ring)

private lemma scale_end (g : Good a c T k) :
    scale a k (R a (k + 1)) ≤ 10 * base a (k + 1) := by
  have hd : 4 ≤ D a k := by linarith [g.large,g.hT]
  have ha := g.ha
  obtain ⟨hl,hu⟩ := widths ha g.hk
  have hs : D a k + (R a (k + 1) - R a k) ^ 2 ≤ 10 * D a k ^ 2 := by
    nlinarith [sq_le_sq' (by linarith : -(3 * D a k) ≤ R a (k + 1) - R a k) hu]
  apply le_trans _ (mul_le_mul_of_nonneg_left (base_step ha g.hk).1 (by norm_num : (0:ℝ) ≤ 10))
  rw [base_eq g.hk, scale]
  exact (mul_le_mul_of_nonneg_right hs
    (show 0 ≤ term (R a k) (k - 1) by unfold term R; positivity)).trans (le_of_eq (by ring))

private lemma base_le_scale (g : Good a c T k) (t : ℝ) : base a k ≤ scale a k t := by
  have ha := g.ha
  rw [base_eq g.hk, scale]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _))
    (by unfold term R; positivity)

private lemma lower_end {N : ℕ} (G : ∀ i ≥ N, Good a c T i) (H : LayerEst c B)
    (hk : N < k) :
    base a k ≤ 2 * exp 3 * U B * mass (cut a N (R a k)) := by
  cases k with
  | zero => omega
  | succ k =>
    have g := G k (by omega)
    have hw := (widths g.ha g.hk).1
    have hd : 4 ≤ D a k := by linarith [g.large,g.hT]
    have h := block_lower g H (N := N) (by omega) le_rfl (by linarith [g.large])
    have ha := g.ha
    have he : D a k * base a k ≤ U B * mass (cut a N (R a (k + 1))) := by
      rw [base_eq g.hk, ← mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith)
        (by unfold term R; positivity)) h
    exact (base_step ha g.hk).2.trans (by
      rw [mul_assoc, mul_assoc (2 * exp 3) (U B)]
      exact mul_le_mul_of_nonneg_left he (by positivity))

private lemma upper_end {N n : ℕ} (G : ∀ i ≥ N, Good a c T i) (H : LayerEst c B)
    (hn : n ∈ dense a N) (hk : N ≤ k) :
    ∑ m ∈ cut a N (R a k), charge a n m ≤ 20 * U B * base a k := by
  have ha := (G N le_rfl).ha
  have hu := U_pos H
  induction k, hk using Nat.le_induction with
  | base =>
    have hem : cut a N (R a N) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro m hm
      obtain ⟨_,hle,i,hi,hlo,_⟩ := (memCut (Y_pos _).le).mp hm
      exact hlo.not_ge (hle.trans (Y_mono.monotone ((R_mono ha).monotone hi)))
    rw [hem, sum_empty]
    exact mul_nonneg (by positivity) (base_pos ha N).le
  | succ k hk ih =>
    have g := G k hk
    have hr := (R_mono ha (Nat.lt_succ_self k)).le
    have h := block_upper g H (G N le_rfl).hk hn hr le_rfl
    rw [← sum_sdiff (cut_mono (N := N) hr)]
    have hh : 2 * base a k ≤ base a (k + 1) :=
      (mul_le_mul_of_nonneg_right (by linarith [g.large,g.hT]) (base_pos ha k).le).trans
        (base_step ha g.hk).1
    have h' : ∑ m ∈ cut a N (R a (k + 1)) \ cut a N (R a k), charge a n m ≤
        U B * scale a k (R a (k + 1)) := by rw [scale, ← mul_assoc]; exact h
    linarith only [h', ih, mul_le_mul_of_nonneg_left (scale_end g) hu.le,
      mul_le_mul_of_nonneg_left hh hu.le]

private noncomputable def L (B : ℝ) := (10 * exp 3 + 1) * U B

private lemma estimates {N : ℕ} {t : ℝ} (G : ∀ i ≥ N, Good a c T i) (H : LayerEst c B)
    (hk : N < k) (hr : R a k ≤ t) (ht : t ≤ R a (k + 1)) :
    scale a k t ≤ L B * mass (cut a N t) ∧
    ∀ n ∈ dense a N, ∑ m ∈ cut a N t, charge a n m ≤ 21 * U B * scale a k t := by
  have g := G k hk.le
  have hu := U_pos H
  have ha := g.ha
  constructor
  · have h := (lower_end G H hk).trans (mul_le_mul_of_nonneg_left
      (mass_mono (cut_mono hr)) (by positivity))
    have hn := mul_nonneg hu.le (mass_nn (cut a N t))
    unfold scale L
    rw [base_eq g.hk] at h
    by_cases hw : 2 * T ≤ t - R a k
    · linarith only [h, block_lower g H hk.le ht hw,
        mul_nonneg (exp_pos 3).le hn]
    · have hw' : (t - R a k) ^ 2 ≤ 4 * D a k := by
        nlinarith [g.hd, g.hT]
      linarith only [h, hn, mul_le_mul_of_nonneg_right hw'
        (show 0 ≤ term (R a k) (k - 1) by unfold term R; positivity)]
  · intro n hn
    rw [← sum_sdiff (cut_mono (N := N) hr)]
    have h := block_upper g H (G N le_rfl).hk hn hr ht
    rw [mul_assoc] at h
    change _ ≤ U B * scale a k t at h
    linarith only [h, upper_end G H hn hk.le,
      mul_le_mul_of_nonneg_left (base_le_scale g t) hu.le]

private lemma charge_est {s : Finset ℕ} {W : ℝ} (ha : 0 < a)
    (hp : ∀ m ∈ s, 0 < m) (hs : 0 < mass s)
    (h : ∀ n ∈ s, ∑ m ∈ s, charge a n m ≤ W) :
    mass s ≤ W ∧
    (∑ n ∈ s, ∑ m ∈ s, (n.gcd m : ℝ) / (n * (m : ℝ))) ≤
      mass s ^ 2 + 2 * mass s * (W * E a) := by
  have he := E_pos ha
  constructor
  · obtain ⟨n,hn⟩ : s.Nonempty := by
      by_contra! h
      simp [mass,h] at hs
    apply le_trans _ (h n hn)
    apply sum_le_sum
    intro m hm
    have := fee_pos n m (hp m hm)
    unfold charge
    apply le_add_of_nonneg_right
    split <;> positivity
  let f (n m : ℕ) := 1 / (n : ℝ) * (if n ≤ m then fee n m else 0)
  have hf : (∑ n ∈ s, ∑ m ∈ s, f n m) ≤ mass s * (W * E a) := by
    rw [mass, sum_mul]
    apply sum_le_sum
    intro n hn
    unfold f
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (div_le_iff₀ he).mp
    rw [sum_div]
    refine le_trans (sum_le_sum fun m _ => ?_) (h n hn)
    exact le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ ∑ n ∈ s, ∑ m ∈ s, (1 / (n : ℝ) * (1 / (m : ℝ)) + f n m + f m n) := by
      refine sum_le_sum fun n hn => sum_le_sum fun m hm => ?_
      have h₁ : 0 ≤ f n m := by
        have := fee_pos n m (hp m hm)
        unfold f
        split <;> positivity
      have h₂ : 0 ≤ f m n := by
        have := fee_pos m n (hp n hn)
        unfold f
        split <;> positivity
      rcases le_total n m with hnm | hmn
      · apply le_add_of_le_of_nonneg _ h₂
        simp only [f, ite_eq_left hnm, fee]
        exact le_of_eq (by ring)
      · rw [add_right_comm]
        apply le_add_of_le_of_nonneg _ h₁
        simp only [f, ite_eq_left hmn, fee, Nat.gcd_comm m n]
        exact le_of_eq (by ring)
    _ = mass s ^ 2 + (∑ n ∈ s, ∑ m ∈ s, f n m) + ∑ m ∈ s, ∑ n ∈ s, f n m := by
      simp only [mass, sq, sum_add_distrib, ← mul_sum, ← sum_mul]
    _ ≤ _ := by
      rw [sum_comm (f := fun m n => f n m)]
      linarith

private lemma L_pos (H : LayerEst c B) : 0 < L B := by
  have := U_pos H
  unfold L
  positivity

private lemma at_scale {N : ℕ} {t : ℝ} (G : ∀ i ≥ N, Good a c T i) (H : LayerEst c B)
    (hk : N < k) (hr : R a k ≤ t) (ht : t ≤ R a (k + 1)) :
    scale a k t ≤ L B * recipSumUpTo (dense a N) (Y t) ∧
    recipSumUpTo (dense a N) (Y t) ≤ 21 * U B * scale a k t ∧
    lcmDefect (dense a N) (Y t) ≤ 42 * U B * L B * E a := by
  have g := G k hk.le
  obtain ⟨h₁,h₂⟩ := estimates G H hk hr ht
  have hsc := (base_pos g.ha k).trans_le (base_le_scale g t)
  have hs := pos_of_mul_pos_right (hsc.trans_le h₁) (L_pos H).le
  have h := charge_est g.ha (s := cut a N t) (fun _ hm => ((memCut (Y_pos _).le).mp hm).1)
    hs (fun n hn => h₂ n ((memCut (Y_pos _).le).mp hn).2.2)
  refine ⟨h₁,h.1,?_⟩
  rw [lcmDefect, sub_le_iff_le_add]
  apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
  refine h.2.trans ?_
  change _ ≤ _ * mass (cut a N t) ^ 2
  have he := E_pos g.ha
  have hu := U_pos H
  linarith only [mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ 42 * U B * mass (cut a N t) * E a by positivity)]

private lemma growth_compare {d w h : ℝ} (hd : 1 ≤ d) (hw : 0 ≤ w)
    (hl : d ≤ h) (hu : h ≤ 4 * d) :
    (1 + (w + 1) ^ 2 / h) * d ≤ 3 * (d + w ^ 2) ∧
    d + w ^ 2 ≤ 4 * ((1 + (w + 1) ^ 2 / h) * d) := by
  have hp : 0 < h := by linarith
  have hh : (w + 1) ^ 2 / h * h = (w + 1) ^ 2 := div_mul_cancel₀ _ hp.ne'
  have hq : 0 ≤ (w + 1) ^ 2 / h := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hl hq, sq_nonneg (w - 1)]
  · nlinarith [mul_le_mul_of_nonneg_left hu hq]

private lemma trunc_Y {t : ℝ} (ht : 1 ≤ t) : truncLog2 (Y t) = t := by
  have he := one_le_exp_iff.mpr (show 0 ≤ t by linarith)
  simp [truncLog2, truncLog, Y, max_eq_left he, max_eq_left ht]

private lemma compare_F {b t : ℝ} (g : Good (b ^ 2) c T k)
    (ht : 1 ≤ t) (hr : R (b ^ 2) k ≤ t) (ht' : t ≤ R (b ^ 2) (k + 1))
    (he : ⌈b * √t⌉₊ - 1 = k) :
    lcmDenseGrowthF b (Y t) ≤ 3 * scale (b ^ 2) k t ∧
    scale (b ^ 2) k t ≤ 4 * lcmDenseGrowthF b (Y t) := by
  have hd : 1 ≤ D (b ^ 2) k := by linarith [g.large,g.hT]
  obtain ⟨hl,hu⟩ := widths g.ha g.hk
  have h' := growth_compare (w := t - R (b ^ 2) k)
    (h := R (b ^ 2) (k + 1) - R (b ^ 2) k + 1) hd (by linarith)
    (by linarith) (by linarith)
  have hf : lcmDenseGrowthF b (Y t) =
      (1 + (t - R (b ^ 2) k + 1) ^ 2 / (R (b ^ 2) (k + 1) - R (b ^ 2) k + 1)) *
        base (b ^ 2) k := by
    simp only [lcmDenseGrowthF, trunc_Y ht, he]
    have hy := trunc_Y (ht.trans ht')
    unfold Y R at hy
    rw [hy, base, term]
    unfold R
    rw [div_pow, ← pow_mul, ← pow_mul]
    ring
  rw [hf, base_eq g.hk, scale]
  have hq : 0 ≤ term (R (b ^ 2) k) (k - 1) := by unfold term R; positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h'.1 hq]
  · linarith only [mul_le_mul_of_nonneg_right h'.2 hq]

private lemma locate {b t : ℝ} (hb : 0 < b) (ht : 1 ≤ t) :
    let i := ⌈b * √t⌉₊ - 1
    R (b ^ 2) i ≤ t ∧ t ≤ R (b ^ 2) (i + 1) := by
  intro i
  have ht' : 0 < t := by linarith
  have hj : 1 ≤ ⌈b * √t⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  have he : i + 1 = ⌈b * √t⌉₊ := Nat.sub_add_cancel hj
  have hl : (i : ℝ) < b * √t := Nat.lt_ceil.mp (by omega)
  have hu : b * √t ≤ ((i + 1 : ℕ) : ℝ) := by rw [he]; exact Nat.le_ceil _
  have hs : (b * √t) ^ 2 = t * b ^ 2 := by rw [mul_pow, sq_sqrt ht'.le, mul_comm]
  unfold R
  rw [div_le_iff₀ (sq_pos_of_pos hb), le_div_iff₀ (sq_pos_of_pos hb), ← hs]
  constructor <;> gcongr

private lemma eventual_bounds {N : ℕ} {b : ℝ} (hb : 0 < b)
    (G : ∀ i ≥ N, Good (b ^ 2) c T i) (H : LayerEst c B) :
    let K := 3 * L B + 84 * U B
    ∀ᶠ x in atTop,
      (lcmDenseGrowthF b x / K ≤ recipSumUpTo (dense (b ^ 2) N) x ∧
        recipSumUpTo (dense (b ^ 2) N) x ≤ K * lcmDenseGrowthF b x) ∧
      lcmDefect (dense (b ^ 2) N) x ≤
        42 * U B * L B * (exp (exp 2 * b ^ 2) - 1) := by
  intro K
  have hu := U_pos H
  have hl := L_pos H
  have hK : 0 < K := by unfold K; positivity
  have ha := sq_pos_of_pos hb
  filter_upwards [eventually_gt_atTop (Y (max 1 (R (b ^ 2) (N + 1))))] with x hx
  let t := log (log x)
  have hx' : 1 < x := (Y_one _).trans_lt hx
  have he : Y t = x := by
    unfold Y t
    rw [exp_log (log_pos hx'), exp_log (zero_lt_one.trans hx')]
  have ht := Y_mono.lt_iff_lt.mp (hx.trans_eq he.symm)
  have ht₁ := (le_max_left _ _).trans ht.le
  let i := ⌈b * √t⌉₊ - 1
  obtain ⟨hr,ht'⟩ := locate hb ht₁
  have hi : N < i := by
    have : N + 1 < i + 1 :=
      (R_mono ha).lt_iff_lt.mp (((le_max_right _ _).trans_lt ht).trans_le ht')
    omega
  obtain ⟨h₁,h₂,h₃⟩ := at_scale G H hi hr ht'
  obtain ⟨hf,hg⟩ := compare_F (G i hi.le) ht₁ hr ht' rfl
  have hpos := (base_pos ha i).trans_le (base_le_scale (G i hi.le) t)
  have hp : 0 ≤ lcmDenseGrowthF b (Y t) := by linarith
  have hs : 0 ≤ recipSumUpTo (dense (b ^ 2) N) (Y t) := mass_nn _
  rw [← he]
  refine ⟨⟨(div_le_iff₀ hK).mpr ?_, ?_⟩, h₃.trans ?_⟩
  · unfold K
    linarith only [hf,h₁,mul_nonneg hu.le hs]
  · unfold K
    linarith only [h₂,mul_le_mul_of_nonneg_left hg hu.le,mul_nonneg hl.le hp]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sub_le_sub ?_ le_rfl
    apply exp_le_exp.mpr
    have he₂ : 5 ≤ exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [exp_one_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_right he₂ ha.le]

end Helpers

/-- **Dense sets with controlled gcd defect.** Let $e$ be Euler's number. There is an absolute
constant $C > 0$ with the following property. Let $C_0 > 0$ be real, and let $F_{C_0}$ be the
growth function of the dense-set construction. Then there is a set $A$ of natural numbers such
that, writing $S_A(x) = \sum_{n \in A,\ 1 \le n \le x} 1/n$ for its harmonic sum up to $x$ and
$\mathcal{E}_A(x)$ for its gcd defect up to $x$, the following two statements hold. First, there
is a constant $K > 0$ with $F_{C_0}(x)/K \le S_A(x) \le K\, F_{C_0}(x)$ for all sufficiently large
real $x$. Second, there is a function $\varepsilon : \mathbb{R} \to \mathbb{R}$ with
$\varepsilon(x) \to 0$ as $x \to \infty$ such that
$\mathcal{E}_A(x) \le C\,(\exp(e^2 C_0^2) - 1 + \varepsilon(x))$ for all sufficiently large
real $x$.

The factor $e^2$ follows the journal version of the source; the arXiv preprint prints
$\exp(C_0^2)$, but its proof, through the factor $e^\ell$ of (35), gives $e^2 C_0^2$.

Source: Terence Tao, *Dense Sets of Natural Numbers with Unusually Large Least Common Multiples*,
INTEGERS 24 (2024), Article A100, Theorem 2(i).
-/
public theorem exists_dense_set_controlled_defect :
    ∃ C : ℝ, 0 < C ∧
    ∀ C₀ : ℝ, 0 < C₀ →
      ∃ A : Set ℕ,
        (∃ K : ℝ, 0 < K ∧
          ∀ᶠ x in atTop,
            lcmDenseGrowthF C₀ x / K ≤ recipSumUpTo A x ∧
            recipSumUpTo A x ≤ K * lcmDenseGrowthF C₀ x) ∧
        ∃ e : ℝ → ℝ,
          Tendsto e atTop (nhds 0) ∧
          ∀ᶠ x in atTop,
            lcmDefect A x ≤ C * (Real.exp (Real.exp 2 * C₀ ^ 2) - 1 + e x)
    := by
  obtain ⟨c,hc,B,hB,h⟩ := recipSum_primeProductLayer_asymp
  have H : LayerEst c B := by
    refine ⟨hc,hB,?_⟩
    intro P x k hp hx hk
    have he := h P k x hp hx hk
    exact ⟨he.1,he.2.1⟩
  have hu := U_pos H
  have hl := L_pos H
  refine ⟨42 * U B * L B, by positivity, ?_⟩
  intro b hb
  obtain ⟨T,N,G⟩ := good_eventually (sq_pos_of_pos hb) hc
  have he := eventual_bounds hb G H
  refine ⟨dense (b ^ 2) N, ⟨3 * L B + 84 * U B, by positivity, he.mono fun _ h => h.1⟩,
    fun _ => 0, tendsto_const_nhds, ?_⟩
  simpa only [add_zero] using he.mono fun _ h => h.2

end

end MetaMathlibExt
