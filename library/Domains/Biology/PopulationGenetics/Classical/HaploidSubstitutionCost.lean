/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Classical.HaploidSelection
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cost of a gene substitution under haploid selection -/

@[expose] public section

open Filter Finset
open scoped Asymptotics

namespace MathlibExt.Biology.PopulationGenetics.Selection

private theorem select_zero_fitness {f : Bool → ℝ} (hf : f true ≠ 0) :
    select f (fun b : Bool => if b then 1 else 0) = fun b => if b then 1 else 0 := by
  funext b
  cases b <;> simp [select, meanFitness, hf]

private theorem substitution_log_bounds {d k : ℝ} (hd : 0 ≤ d) (hdk : d ≤ k)
    (hx : 0 < 1 - d) : (1 - k) * (-Real.log (1 - d)) ≤ d ∧ d ≤ -Real.log (1 - d) := by
  have hlo : d ≤ -Real.log (1 - d) := by linarith [Real.log_le_sub_one_of_pos hx]
  have hhi := mul_le_mul_of_nonneg_left (neg_le_neg (Real.one_sub_inv_le_log_of_pos hx)) hx.le
  rw [neg_sub, mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at hhi
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hdk 1) (hd.trans hlo)).trans
    (by linarith), hlo⟩

/-- In a two-type haploid population, the fitter type has initial frequency `p₀` with
`0 < p₀ ≤ 1` and fitness `1`; the other type starts at `1 - p₀` and has fitness `1 - k`.
Write `q k n` for the latter frequency before selection in generation `n`, obtained by iterating
one generation of haploid selection. For each `0 < k ≤ 1` this sequence is summable, so the
cumulative fraction of selective deaths `D(k) = k * ∑' n, q k n` is finite. For fixed `p₀`,
`D(k) = -log p₀ + O(k)` as `k` tends to zero from above.

Source: J. B. S. Haldane, *The cost of natural selection*, Journal of Genetics 55 (1957),
pp. 514–516, (1)–(3) (not read; unverified). -/
theorem haploid_substitution_cost {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    let q : ℝ → ℕ → ℝ := fun k n =>
      (fun f => select f (fun b : Bool => if b then 1 else 1 - k))^[n]
        (fun b => if b then p₀ else 1 - p₀) false
    (∀ k, 0 < k → k ≤ 1 → Summable (q k)) ∧
      (fun k => k * (∑' n, q k n) + Real.log p₀) =O[nhdsWithin 0 (Set.Ioi 0)] (fun k => k) := by
  intro q
  suffices h : ∀ k, 0 < k → k ≤ 1 →
      Summable (q k) ∧ |k * (∑' n, q k n) + Real.log p₀| ≤ -Real.log p₀ * k by
    refine ⟨fun k hk hk₁ => (h k hk hk₁).1, Asymptotics.IsBigO.of_bound (-Real.log p₀) ?_⟩
    have hpos : ∀ᶠ k : ℝ in nhdsWithin 0 (Set.Ioi 0), k ∈ Set.Ioi (0 : ℝ) :=
      self_mem_nhdsWithin
    have hlt : ∀ᶠ k : ℝ in nhdsWithin 0 (Set.Ioi 0), k ∈ Set.Iio (1 : ℝ) :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hpos, hlt] with k hk hk₁
    simpa only [Real.norm_eq_abs, abs_of_pos (Set.mem_Ioi.mp hk)] using
      (h k (Set.mem_Ioi.mp hk) (Set.mem_Iio.mp hk₁).le).2
  intro k hk hk₁
  let a : ℕ → ℝ := fun n => (1 - p₀) * (1 - k) ^ n
  let z : ℕ → ℝ := fun n => p₀ + a n
  have ha (n : ℕ) : 0 ≤ a n := mul_nonneg (sub_nonneg.mpr hp₁) (pow_nonneg (sub_nonneg.mpr hk₁) n)
  have hpz (n : ℕ) : p₀ ≤ z n := le_add_of_nonneg_right (ha n)
  have hz (n : ℕ) : 0 < z n := hp₀.trans_le (hpz n)
  have hz₀ : z 0 = 1 := by simp [z, a]
  have hq (n : ℕ) : q k n = a n / z n := by
    let f : Bool → ℝ := fun b => if b then p₀ else 1 - p₀
    by_cases h : k = 1
    · subst k
      let w : Bool → ℝ := fun b => if b then 1 else 0
      have hsel : select f w = w := select_zero_fitness hp₀.ne'
      have hfix : select w w = w := select_zero_fitness one_ne_zero
      change (fun g => select g (fun b : Bool => if b then 1 else 1 - 1))^[n] f false = _
      simp only [sub_self]
      change (fun g => select g w)^[n] f false = _
      cases n with
      | zero => simp [f, a, hz₀]
      | succ n =>
        rw [Function.iterate_succ_apply, hsel,
          Function.iterate_fixed (f := fun g => select g w) hfix]
        simp [w, a, pow_succ]
    · let w : Bool → ℝ := fun b => if b then 1 else 1 - k
      have hw (b : Bool) : 0 < w b := by
        cases b <;> simp [w, sub_pos.mpr (lt_of_le_of_ne hk₁ h)]
      have hf (b : Bool) : 0 ≤ f b := by cases b <;> simp [f, hp₀.le, sub_nonneg.mpr hp₁]
      have hsum : ∑ b, f b = 1 := by simp [f]
      change (fun g => select g w)^[n] f false = _
      rw [iterate_select hw hf hsum]
      simp [f, w, a, z]
  have hq₀ (n : ℕ) : 0 ≤ q k n := by rw [hq]; exact div_nonneg (ha n) (hz n).le
  have hq₁ (n : ℕ) : q k n ≤ 1 := by
    rw [hq, div_le_one (hz n)]
    exact le_add_of_nonneg_left hp₀.le
  have hsq : Summable (q k) := by
    refine (((summable_geometric_of_lt_one (sub_nonneg.mpr hk₁) (sub_lt_self 1 hk)).mul_left
      (1 - p₀)).div_const p₀).of_nonneg_of_le hq₀ fun n => ?_
    rw [hq]
    exact div_le_div_of_nonneg_left (ha n) hp₀ (hpz n)
  have hratio (n : ℕ) : 1 - k * q k n = z (n + 1) / z n := by
    rw [hq]
    field_simp [(hz n).ne']
    dsimp [z, a]
    rw [pow_succ]
    ring
  have hb (n : ℕ) := substitution_log_bounds (mul_nonneg hk.le (hq₀ n))
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hq₁ n) hk.le)
    (show 0 < 1 - k * q k n by rw [hratio]; exact div_pos (hz _) (hz _))
  have htel (N : ℕ) : ∑ n ∈ range N, -Real.log (1 - k * q k n) = -Real.log (z N) := by
    induction N with
    | zero => simp [hz₀]
    | succ N ih =>
      rw [sum_range_succ, ih, hratio, Real.log_div (hz _).ne' (hz _).ne']
      ring
  have hzlim : Tendsto z atTop (nhds p₀) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hk₁) (sub_lt_self 1 hk)
    simpa [z, a] using tendsto_const_nhds (x := p₀) |>.add
      (tendsto_const_nhds (x := 1 - p₀) |>.mul hpow)
  have hloglim : Tendsto (fun n => -Real.log (z n)) atTop (nhds (-Real.log p₀)) :=
    ((Real.continuousAt_log hp₀.ne').tendsto.comp hzlim).neg
  have hdlim : Tendsto (fun N : ℕ => ∑ n ∈ range N, k * q k n) atTop
      (nhds (k * ∑' n, q k n)) := by
    simpa only [tsum_mul_left] using (hsq.mul_left k).hasSum.tendsto_sum_nat
  have hle := le_of_tendsto_of_tendsto' hdlim hloglim fun N => by
    rw [← htel N]
    exact sum_le_sum fun n _ => (hb n).2
  have hge := le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul hloglim) hdlim fun N => by
    rw [← htel N, mul_sum]
    exact sum_le_sum fun n _ => (hb n).1
  refine ⟨hsq, ?_⟩
  rw [abs_of_nonpos (by linarith [hle])]
  linarith [hge]

end MathlibExt.Biology.PopulationGenetics.Selection
