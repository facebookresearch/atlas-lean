/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.Refinement
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Real Filter Set Topology

private noncomputable abbrev d : ℝ := 2 / log 2
private noncomputable abbrev c : ℝ := log 2 / 2
private noncomputable abbrev aN (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev rho (n k : ℕ) : ℝ := n / (k : ℝ)
private noncomputable abbrev remF (n : ℕ) : ℝ := log n.factorial - ((n : ℝ) * log n - n)
private theorem cpos : 0 < c := half_pos (log_pos (by norm_num))
private theorem dpos : 0 < d := div_pos (by norm_num) (log_pos (by norm_num))
private theorem cd : c * d = 1 := by unfold c d; field_simp
private theorem logs_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- **Reference mean class size.** For $n>1$, write $d=2/\log 2$. The reference mean is
$b(n)=d(\log n-\log(d\log n))=\alpha_0(n)-1-d$. The same formula with $\log0=0$ is used at
$n=0,1$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.3–3.6)][heckelPanagiotou2024],
for ordinary partial-profile means.
The formula above defines the version used here. -/
@[expose] public noncomputable def meanCenter (n : ℕ) : ℝ := alphaReal n - (1 + 2 / log 2)

private theorem mean_eq (n : ℕ) : meanCenter n = d * (log n - log (d * log n)) := by
  unfold meanCenter alphaReal d; ring

private theorem stir_rem {m : ℕ} (hm : 0 < m) : 0 ≤ remF m ∧ remF m ≤ 1 + log m := by
  have hpi := log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
  have hlo := Stirling.le_log_factorial_stirling hm.ne'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hhi := Stirling.log_stirlingSeq'_antitone (Nat.zero_le l)
  change log (Stirling.stirlingSeq (l + 1)) ≤ log (Stirling.stirlingSeq 1) at hhi
  have hp : (0 : ℝ) < (l + 1 : ℕ) := by positivity
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
    log_div (exp_pos _).ne' (by positivity), log_sqrt (by norm_num), log_exp,
    log_mul (by norm_num) hp.ne', log_div hp.ne' (exp_pos _).ne', log_exp] at hhi
  unfold remF
  constructor <;> linarith only [hlo, hhi, log_natCast_nonneg (l + 1), hpi]

private theorem base_expand {n k a : ℕ} (hn : 0 < n) (hk : 0 < k) :
    let y := d * log n
    let b := meanCenter n
    let r := rho n k
    let T := (a : ℝ) - r
    saddleBase n k a / k - c * a * (b - r) =
      r * (log y - log a) + (log r - log y) + c * (a - b) + 1 + (1 - c) * T +
        c * T * (a - b) + (remF n - remF k) / k - remF a := by
  intro y b r T
  have hx : c * b + log y = log n := by
    dsimp [b, y]; rw [mean_eq, ← mul_assoc, cd, one_mul]; ring
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  dsimp only [saddleBase, remF, T, r, rho]
  rw [log_div (by exact_mod_cast hn.ne') hk', Nat.cast_choose_two ℝ]
  rw [← hx]
  dsimp only [c]
  field_simp [hk']
  ring

private structure Geometry (n : ℕ) (B : ℝ) : Prop where
  xn : 1 ≤ log n
  xx : 1 ≤ log (log n)
  apos : 10 ≤ aN n
  lower : d * log n / 2 ≤ aN n
  upper : (aN n : ℝ) ≤ d * log n
  close : d * log n - aN n ≤ B * log (log n)
  small : (d * log n) * log n ≤ n
  phase : (aN n : ℝ) - meanCenter n ∈ Icc d (1 + d)

private theorem geom : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, Geometry n B := by
  obtain ⟨B, hB, hb⟩ := alpha_scale_control
  refine ⟨B, hB, ?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1)).const_mul_left d
  have hpow := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsmall.eventuallyLE
  filter_upwards [hb, alphaFloor_tendsto.eventually_ge_atTop 10, hpow,
    (tendsto_log_atTop.comp logs_top).eventually_ge_atTop 3] with n h ha hp hy
  change 3 ≤ log (log n) at hy
  obtain ⟨hY, hX, hbound, hlo, _⟩ := h
  have hD : 1 ≤ d := (le_div_iff₀ (log_pos (by norm_num))).mpr (by linarith [log_two_lt_d9])
  have hα : 0 ≤ alphaReal n := by
    by_contra! hn
    have hz := Nat.floor_eq_zero.mpr (show alphaReal n < 1 by linarith); omega
  have hfl := Nat.floor_le hα
  have hfu := Nat.lt_floor_add_one (alphaReal n)
  change (aN n : ℝ) ≤ alphaReal n at hfl
  change alphaReal n < (aN n : ℝ) + 1 at hfu
  have hz : alphaReal n = d * log n - d * log (d * log n) + d + 1 := by unfold alphaReal d; ring
  have hlog := log_mul dpos.ne' (show log n ≠ 0 by linarith)
  have hh : 2 ≤ log (d * log n) := by rw [hlog]; linarith [log_nonneg hD]
  refine ⟨hX, hY, ha, by linarith only [hlo], ?_, ?_, ?_, ?_⟩
  · rw [hz] at hfl; nlinarith only [hfl, hD, mul_le_mul_of_nonneg_left hh dpos.le]
  · change |(aN n : ℝ) - d * log n| ≤ _ at hbound
    linarith only [(abs_le.mp hbound).1]
  · change ‖d * (log n) ^ (2 : ℝ)‖ ≤ ‖(n : ℝ) ^ (1 : ℝ)‖ at hp
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_one, norm_eq_abs,
      abs_of_nonneg (mul_nonneg dpos.le (sq_nonneg _)), norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _)] at hp
    nlinarith only [hp]
  · change d ≤ (aN n : ℝ) - (alphaReal n - (1 + d)) ∧
        (aN n : ℝ) - (alphaReal n - (1 + d)) ≤ 1 + d
    constructor <;> linarith only [hfl, hfu]

private theorem error_at_mean {n k : ℕ} {B : ℝ} (g : Geometry n B) (hk : 0 < k)
    (hT : (aN n - rho n k : ℝ) ∈ Icc (0 : ℝ) 5) :
    |saddleBase n k (aN n) / k - c * aN n * (meanCenter n - rho n k)| ≤
      (B + 60) * log (log n) := by
  let a := aN n
  let y := d * log n
  let b := meanCenter n
  let r := rho n k
  let T := (a : ℝ) - r
  change T ∈ Icc (0 : ℝ) 5 at hT
  have hd : d ≤ 4 := (div_le_iff₀ (log_pos (by norm_num))).mpr (by linarith [log_two_gt_d9])
  have hc : c ≤ 1 := by dsimp [c]; linarith [log_two_lt_d9]
  have h10 : (10 : ℝ) ≤ a := by exact_mod_cast g.apos
  have ha : 0 < (a : ℝ) := by linarith
  have hy : 0 < y := mul_pos dpos (by linarith [g.xn])
  have hn : 0 < n := by
    by_contra! h
    have he : n = 0 := by omega
    have hbad := g.xn
    norm_num [he] at hbad
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have he : (k : ℝ) * r = n := mul_div_cancel₀ _ hk'.ne'
  have hrl : 1 ≤ r := by dsimp [T] at hT; linarith [hT.2]
  have hr : 0 < r := by linarith
  have hra : r ≤ (a : ℝ) := by dsimp [T] at hT; linarith [hT.1]
  have hay : (a : ℝ) ≤ y := g.upper
  have hry : y ≤ 4 * r := by
    have h := g.lower; change y / 2 ≤ (a : ℝ) at h
    dsimp [T] at hT; linarith [hT.2]
  have hXk : log n ≤ k := by
    apply le_of_mul_le_mul_left _ hy
    calc
      y * log n ≤ (n : ℝ) := g.small
      _ = k * r := he.symm
      _ ≤ k * y := mul_le_mul_of_nonneg_left (hra.trans hay) hk'.le
      _ = _ := mul_comm ..
  have hlog : 0 ≤ log y - log a := sub_nonneg.mpr (log_le_log ha hay)
  have hlog' : r * (log y - log a) ≤ B * log (log n) := by
    have h := log_le_sub_one_of_pos (div_pos hy ha)
    rw [log_div hy.ne' ha.ne'] at h
    refine ((mul_le_mul_of_nonneg_right hra hlog).trans
      (mul_le_mul_of_nonneg_left h ha.le)).trans ?_
    have hc' : (a : ℝ) * (y / a - 1) = y - a := by field_simp
    rw [hc']; exact g.close
  have hly : log y - log 4 ≤ log r := by
    have h := log_le_log hy hry; rw [log_mul (by norm_num) hr.ne'] at h; linarith
  have hly' := log_le_log hr (hra.trans hay)
  have h4 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have haLog : log a ≤ 3 + log (log n) := by
    refine (log_le_log ha hay).trans ?_
    rw [show log y = log d + log (log n) from log_mul dpos.ne' (by linarith [g.xn])]
    linarith [log_le_sub_one_of_pos dpos]
  have hnR := stir_rem hn
  have hkR := stir_rem hk
  have haR := stir_rem (show 0 < a by exact_mod_cast ha)
  have hlk := log_le_sub_one_of_pos hk'
  have hrlo : -(2 : ℝ) ≤ (remF n - remF k) / k := (le_div_iff₀ hk').mpr (by linarith [hnR.1, hkR.2])
  have hrhi : (remF n - remF k) / k ≤ 2 := (div_le_iff₀ hk').mpr (by linarith [hnR.2, hkR.1])
  have hb : 0 ≤ (a : ℝ) - b := dpos.le.trans g.phase.1
  have hb' : (a : ℝ) - b ≤ 5 := by linarith [g.phase.2]
  have mid : 0 ≤ c * (a - b) + 1 + (1 - c) * T + c * T * (a - b) ∧
      c * (a - b) + 1 + (1 - c) * T + c * T * (a - b) ≤ 36 := by
    have h1 : c * (a - b) ≤ 1 * 5 := mul_le_mul hc hb' hb (by norm_num)
    have h2 : (1 - c) * T ≤ 1 * 5 := mul_le_mul (by linarith [cpos]) hT.2 hT.1 (by norm_num)
    have h3 : c * T * (a - b) ≤ (1 * 5) * 5 := mul_le_mul
      (mul_le_mul hc hT.2 hT.1 (by norm_num)) hb' hb (by norm_num)
    constructor
    · positivity [cpos, sub_nonneg.mpr hc, hT.1]
    · linarith
  rw [base_expand hn hk, abs_le]
  change _ ≤ r * (log y - log a) + (log r - log y) + c * (a - b) + 1 + (1 - c) * T +
    c * T * (a - b) + (remF n - remF k) / k - remF a ∧ _
  have hbp : 0 ≤ B * log (log n) := (mul_nonneg hr.le hlog).trans hlog'
  constructor <;> nlinarith only [mid.1, mid.2, hlog', hbp, hrlo, hrhi, haR.1, haR.2, haLog,
    mul_nonneg hr.le hlog, hly, hly', h4, g.xx]

private structure SignTests (n j : ℕ) (D : ℝ) : Prop where
  high : ∀ k : ℕ, 0 < k → 1 ≤ expected n k (aN n - j) →
    c * aN n * (rho n k - meanCenter n) ≤ D * log (log n)
  low : ∀ k : ℕ, 0 < k → (aN n - rho n k : ℝ) ∈ Icc (5 / 2 : ℝ) 5 →
    expected n k (aN n - j) < 1 → c * aN n * (meanCenter n - rho n k) ≤ D * log (log n)

private theorem signTests {j : ℕ} (hj : j ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, SignTests n j D := by
  obtain ⟨B, hB, hg⟩ := geom
  obtain ⟨H, hH, htests⟩ := first_moment_tests hj
  let D := B + 60 + H + 3
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  filter_upwards [hg, alphaFloor_tendsto.eventually htests, eventually_ge_atTop 2] with n g ht hn
  let a := aN n
  let b := meanCenter n
  have h10 : (10 : ℝ) ≤ a := by exact_mod_cast g.apos
  have hap : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have hTmax : (a : ℝ) - b ≤ 5 := by
    have hd : d ≤ 4 := (div_le_iff₀ (log_pos (by norm_num))).mpr (by linarith [log_two_gt_d9])
    linarith only [g.phase.2, hd]
  have hcov : (a : ℝ) ≤ n := calc
    _ ≤ d * log n := g.upper
    _ ≤ d * log n * log n := by
      simpa using mul_le_mul_of_nonneg_left g.xn (mul_nonneg dpos.le (log_natCast_nonneg n))
    _ ≤ _ := g.small
  constructor
  · intro k hk he
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    by_cases hr : rho n k ≤ b
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg cpos.le hap) (sub_nonpos.mpr hr)).trans
        (mul_nonneg (by dsimp [D]; positivity) (by linarith [g.xx]))
    have hfit := expected_pos_feasible (lt_of_lt_of_le zero_lt_one he)
    have hnk : n ≤ k * a := hfit.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hra : rho n k ≤ a := (div_le_iff₀ hk').mpr (by exact_mod_cast (Nat.mul_comm k a ▸ hnk))
    have herr := abs_le.mp (error_at_mean g hk (show a - rho n k ∈ Icc (0 : ℝ) 5 from
      ⟨sub_nonneg.mpr hra, by linarith only [hTmax, lt_of_not_ge hr]⟩))
    have hmin : -H ≤ saddleBase n k a / k := (le_div_iff₀ hk').mpr ((ht n k hk).1 he)
    change _ ≤ (B + 60 + H + 3) * log (log n)
    nlinarith only [herr.2, hmin, mul_le_mul_of_nonneg_left g.xx hH.le, g.xx]
  · intro k hk hT he
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hnk : k < n := by
      have hr : 1 < rho n k := by change _ ∈ Icc _ _ at hT; linarith [hT.2]
      exact_mod_cast (one_lt_div hk').mp hr
    have hja : j ≤ a := by have hh := g.apos; omega
    have hnkt : n ≤ k * (a - j) := by
      have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
      have hr : rho n k ≤ a - (j : ℝ) := by linarith only [hT.1, hj']
      have h := (div_le_iff₀ hk').mp hr
      rw [← Nat.cast_sub hja, mul_comm] at h
      exact_mod_cast h
    have hnk' : n ≤ k * a := hnkt.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hX : log n ≤ k := by
      apply le_of_mul_le_mul_left _ (show 0 < d * log n by have hp := g.xn; positivity [dpos])
      calc
        _ ≤ (n : ℝ) := g.small
        _ ≤ (k : ℝ) * a := by exact_mod_cast hnk'
        _ ≤ _ := by rw [mul_comm (d * log n)]; exact mul_le_mul_of_nonneg_left g.upper hk'.le
    have hh3 : k * (a - j) + 1 ≤ n ^ 3 := by
      have h₁ : k * (a - j) ≤ n * n := Nat.mul_le_mul hnk.le
        ((Nat.sub_le _ _).trans (by exact_mod_cast hcov))
      nlinarith [Nat.mul_le_mul_right (n * n) hn]
    have hlog : log ((k * (a - j) + 1 : ℕ) : ℝ) ≤ 3 * log n := by
      have h3 := log_le_log (show (0 : ℝ) < (k * (a - j) + 1 : ℕ) by positivity)
        (show ((k * (a - j) + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 by exact_mod_cast hh3)
      simpa only [log_pow, Nat.cast_ofNat] using h3
    have h0 := log_nonpos (expected_nonnegative n k (a - j)) he.le
    have hl := ((ht n k hk).2 hT).trans (log_expected_le_saddleLog_le hnk hnkt).2
    have hbase : saddleBase n k a / k ≤ H + 3 := (div_le_iff₀ hk').mpr (by linarith)
    have herr := abs_le.mp (error_at_mean g hk (show a - rho n k ∈ Icc (0 : ℝ) 5 from
      ⟨by linarith [hT.1], hT.2⟩))
    change _ ≤ (B + 60 + H + 3) * log (log n)
    nlinarith only [herr.1, hbase, mul_le_mul_of_nonneg_left g.xx (by positivity : 0 ≤ H + 3)]

private theorem round_mean {n : ℕ} {x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    let k := ⌈n / x⌉₊
    0 < k ∧ rho n k ≤ x ∧ x - x ^ 2 / n ≤ rho n k := by
  intro k
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : 0 < k := Nat.ceil_pos.mpr (div_pos hn' hx)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (n : ℝ) ≤ (k : ℝ) * x := (div_le_iff₀ hx).mp (Nat.le_ceil _)
  have h2 : (k : ℝ) * x ≤ n + x := by
    have hc : (k : ℝ) < n / x + 1 := Nat.ceil_lt_add_one (div_pos hn' hx).le
    have h := mul_lt_mul_of_pos_right hc hx
    rw [add_mul, div_mul_cancel₀ _ hx.ne', one_mul] at h
    exact h.le
  have hr : rho n k * k = n := div_mul_cancel₀ _ hk'.ne'
  have he : x - rho n k ≤ x / k := (le_div_iff₀ hk').mpr (by nlinarith only [h2, hr])
  have hb : x / k ≤ x ^ 2 / n := (div_le_div_iff₀ hk' hn').mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left h1 hx.le])
  exact ⟨hk, (div_le_iff₀ hk').mpr (by linarith only [h1]), by linarith only [he, hb]⟩

/-- **Localization of all three unordered first-moment thresholds.** For each $j\in\{0,1,2\}$,
let $K$ be the first $k$ for which the expected number of proper unordered colorings with class
sizes bounded by $\lfloor\alpha_0(n)\rfloor-j$ is at least one. For all sufficiently large $n$,
$K>0$ and $|n/K-b(n)|\le C\log\log n/\log n$ for a constant $C>0$, where
$b(n)=\alpha_0(n)-1-2/\log2$. The estimate holds along every integer $n$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024],
for the bounded first-moment crossing.
The quantitative localization of the crossing is derived here. -/
public theorem threshold_location_rate {j : ℕ} (hj : j ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let K := threshold n (⌊alphaReal n⌋₊ - j)
      0 < K ∧ |n / (K : ℝ) - meanCenter n| ≤ C * log (log n) / log n := by
  obtain ⟨B, _, hgeom⟩ := geom
  obtain ⟨D, hD, htests⟩ := signTests hj
  refine ⟨2 * (D + 2), by positivity, ?_⟩
  have hcube := (isLittleO_log_rpow_rpow_atTop (3 : ℝ)
    (by norm_num : (0 : ℝ) < 1)).const_mul_left (d ^ 3)
  have hpoly := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hcube.eventuallyLE
  have hsmall := logs_top.eventually (Real.isLittleO_log_id_atTop.bound
    (show 0 < 1 / (32 * (D + 1)) by positivity))
  have hd : d ≤ 3 := (div_le_iff₀ (log_pos (by norm_num))).mpr (by linarith [log_two_gt_d9])
  have hd2 : 8 / 3 ≤ d := (le_div_iff₀ (log_pos (by norm_num))).mpr (by linarith [log_two_lt_d9])
  have hc1 : c ≤ 1 := by dsimp [c]; linarith [log_two_lt_d9]
  filter_upwards [hgeom, htests, hpoly, hsmall, eventually_ge_atTop 2,
    logs_top.eventually_ge_atTop 16] with n g tests hpoly hsmall hn hx16
  intro K
  let X := log n
  let Y := log (log n)
  let y := d * X
  let a := aN n
  let b := meanCenter n
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hx : 0 < X := by change 16 ≤ X at hx16; linarith
  have hy : 1 ≤ Y := g.xx
  have h16 : 16 ≤ y := by dsimp only [y]; nlinarith [mul_le_mul_of_nonneg_right hd2 hx.le]
  have hyy : 0 < y := by linarith
  have ha10 : (10 : ℝ) ≤ a := by exact_mod_cast g.apos
  have hca : 0 < c * a := mul_pos cpos (by linarith)
  have hX : X / 2 ≤ c * a := by
    have hh := mul_le_mul_of_nonneg_left g.lower cpos.le
    change X / 2 ≤ c * (a : ℝ)
    change c * (d * X / 2) ≤ c * (a : ℝ) at hh
    rw [mul_div_assoc', ← mul_assoc, cd, one_mul] at hh
    exact hh
  have hyt : y ^ 3 ≤ (n : ℝ) := by
    change ‖d ^ 3 * X ^ (3 : ℝ)‖ ≤ ‖(n : ℝ) ^ (1 : ℝ)‖ at hpoly
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_one, norm_eq_abs,
      abs_of_nonneg (by positivity [dpos]), norm_eq_abs, abs_of_pos hn'] at hpoly
    simpa only [y, mul_pow] using hpoly
  have hmesh : y ^ 2 / n * y ≤ 1 := by
    have h' : y ^ 2 / n * y = y ^ 3 / n := by ring
    rw [h']; exact (div_le_one hn').mpr hyt
  have hmesh' : y ^ 2 / n ≤ 1 / 16 := by
    nlinarith [mul_le_mul_of_nonneg_left h16 (by positivity : 0 ≤ y ^ 2 / n)]
  let e := (D + 1) * Y / (c * a)
  have he0 : 0 < e := div_pos (mul_pos (by linarith) (by linarith)) hca
  have heq : e * (c * a) = (D + 1) * Y := div_mul_cancel₀ _ hca.ne'
  have he1 : e ≤ 1 / 16 := by
    change ‖Y‖ ≤ 1 / (32 * (D + 1)) * ‖X‖ at hsmall
    rw [norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Y), norm_eq_abs, abs_of_pos hx] at hsmall
    have hsm : Y ≤ X / (32 * (D + 1)) := by simpa only [one_div_mul_eq_div] using hsmall
    have h := (le_div_iff₀ (by positivity)).mp hsm
    apply (div_le_iff₀ hca).mpr
    nlinarith only [h, hX]
  have hab : (a : ℝ) - b ≤ 4 := by linarith only [g.phase.2, hd]
  have hba : b ≤ (a : ℝ) := by linarith only [g.phase.1, dpos]
  have hpos : 0 < b - e := by linarith
  let m := ⌈(n : ℝ) / (b - e)⌉₊
  obtain ⟨hm, hrl, hrr⟩ := round_mean hn0 hpos
  change rho n m ≤ b - e at hrl
  change b - e - (b - e) ^ 2 / n ≤ rho n m at hrr
  have hcap : b - e ≤ y := by linarith only [hba, g.upper, he0]
  have hemod : (b - e) ^ 2 / n ≤ y ^ 2 / n := by gcongr
  have hmT : (a - rho n m : ℝ) ∈ Icc (5 / 2 : ℝ) 5 := by
    constructor <;> linarith only [g.phase.1, hd2, hab, he0, he1, hrl, hrr, hemod, hmesh']
  have hmE : 1 ≤ expected n m (a - j) := by
    by_contra! hbad
    have htest := tests.low m hm hmT hbad
    nlinarith only [htest, heq, hy, mul_le_mul_of_nonneg_left hrl hca.le]
  have htpos : 0 < a - j := by have h := g.apos; omega
  obtain ⟨_, hE, hfirst, _⟩ := threshold_first_crossing n htpos
  change 1 ≤ expected n K (a - j) at hE
  have hKm : K ≤ m := hfirst _ hmE
  have hK : 0 < K := by
    by_contra! h
    have h0 : K = 0 := by omega
    have hh := expected_pos_feasible (lt_of_lt_of_le zero_lt_one hE)
    rw [h0, zero_mul] at hh; omega
  refine ⟨hK, ?_⟩
  have hrK : rho n m ≤ rho n K := div_le_div_of_nonneg_left hn'.le
    (by exact_mod_cast hK) (by exact_mod_cast hKm)
  have hca' : c * a ≤ y := (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg a)).trans
    (by simpa only [one_mul] using g.upper)
  have hmeshY : c * a * (y ^ 2 / n) ≤ Y := by
    calc
      _ ≤ y * (y ^ 2 / n) := mul_le_mul_of_nonneg_right hca' (by positivity)
      _ ≤ 1 := by simpa only [mul_comm] using hmesh
      _ ≤ Y := hy
  have hlow : c * a * (b - rho n K) ≤ (D + 2) * Y := by
    have h := mul_le_mul_of_nonneg_left (show b - rho n K ≤ e + y ^ 2 / n by linarith) hca.le
    nlinarith only [h, heq, hmeshY]
  have hhigh := tests.high K hK hE
  have haErr : c * a * |rho n K - b| ≤ (D + 2) * Y := by
    rcases abs_cases (rho n K - b) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;>
      nlinarith only [hlow, hhigh, hy]
  apply (le_div_iff₀ hx).mpr
  change |rho n K - b| * X ≤ _
  nlinarith only [haErr, mul_le_mul_of_nonneg_right hX (abs_nonneg (rho n K - b))]

/-- **Coarse logarithmic factorial remainder.** For each nonnegative integer $m$,
$0\le\log(m!)-(m\log m-m)\le1+\log m$, with $\log0=0$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.3–3.6)][heckelPanagiotou2024],
for ordinary partial-profile means.
The inequality or limit above is derived here as an auxiliary estimate. -/
public theorem factorial_log_remainder (m : ℕ) :
    0 ≤ log m.factorial - ((m : ℝ) * log m - m) ∧
    log m.factorial - ((m : ℝ) * log m - m) ≤ 1 + log m := by
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · simp
  · exact stir_rem hm

end SimpleGraph.BoundedColoring
