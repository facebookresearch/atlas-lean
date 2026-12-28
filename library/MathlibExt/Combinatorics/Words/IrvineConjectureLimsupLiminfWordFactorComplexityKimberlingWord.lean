/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.Combinatorics.InfiniteWord.IrvineConjecture
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Words.KimberlingRightSpecialFactors

/-!
# Factor complexity of Kimberling's word

`limsup_liminf_wordFactorComplexity_kimberlingWord` computes the upper and lower limits of
$\rho(n)/n$, where $\rho(n)$ is the number of factors of length $n$ of Kimberling's word.

## Implementation notes

Write $K_m$ for the length of the $m$-th Kimberling block and $S_m = K_0 + \cdots + K_m$.
Kimberling's word has one right-special factor of each length, and two exactly when
$2 S_m < n \le 2 S_m + K_m$ for some $m$ (`rightSpecialFactors_kimberlingWord_ncard`). Summing the
first differences of the complexity (`wordFactorComplexity_succ_eq_add_rightSpecial`) gives
$\rho(n) = 1 + n + c(n)$, where $c(n)$ counts the lengths below $n$ in these windows. On the window
$2 S_m + 1 \le n \le 2 S_m + K_m + 1$ the ratio $\rho(n)/n$ increases, and on the following gap,
up to $2 S_{m+1} + 1$, it decreases. So the upper limit is the limit of the values at the window
ends and the lower limit is the limit of the values at the window starts. The block lengths satisfy
$K_{m+2} = 2 K_{m+1} + 2 K_m$ (`length_kimberlingBlock_add_two`), so $K_{m+1}/K_m$ tends to
$1 + \sqrt 3$, and $3 S_m + 2 = K_{m+1} + 2 K_m$; the two limits follow from these.
-/

namespace MetaMathlibExt

open Filter Topology

namespace limsup_liminf_wordFactorComplexity_kimberlingWord

/-- The length `K_m` of the `m`-th Kimberling block. -/
private abbrev L (m : ℕ) : ℕ := (kimberlingBlock m).length

/-- `P_m = K_0 + ⋯ + K_{m-1}`. -/
private def P (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, L j

/-- `S_m = K_0 + ⋯ + K_m`. -/
private def S (m : ℕ) : ℕ := ∑ j ∈ Finset.range (m + 1), L j

private theorem S_eq (m : ℕ) : S m = P m + L m := Finset.sum_range_succ _ _

private theorem S_succ (m : ℕ) : S (m + 1) = S m + L (m + 1) := Finset.sum_range_succ _ _

private theorem P_succ (m : ℕ) : P (m + 1) = S m := rfl

private theorem S_zero : S 0 = 1 := rfl

private theorem L_pos (m : ℕ) : 0 < L m :=
  (Nat.two_pow_pos m).trans_le (two_pow_le_length_kimberlingBlock m)

private theorem two_mul_L_le (m : ℕ) : 2 * L m ≤ L (m + 1) := by
  cases m with
  | zero => decide
  | succ m =>
    have h := length_kimberlingBlock_add_two m
    change 2 * L (m + 1) ≤ L (m + 2)
    simp only [L] at *
    omega

private theorem S_mono {m m' : ℕ} (h : m ≤ m') : S m ≤ S m' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))

/-- `3 S_m + 2 = K_{m+1} + 2 K_m`. -/
private theorem three_mul_S (m : ℕ) : 3 * S m + 2 = L (m + 1) + 2 * L m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := length_kimberlingBlock_add_two m
    change 3 * S (m + 1) + 2 = L (m + 2) + 2 * L (m + 1)
    rw [S_succ]
    simp only [L] at *
    omega

/-- The lengths with two right-special factors. -/
private def Cov (n : ℕ) : Prop := ∃ m, 2 * S m < n ∧ n ≤ 2 * S m + L m

open Classical in
/-- The number of lengths below `n` with two right-special factors. -/
private noncomputable def c (n : ℕ) : ℕ := ((Finset.range n).filter Cov).card

open Classical in
private theorem c_succ (n : ℕ) : c (n + 1) = c n + if Cov n then 1 else 0 := by
  unfold c
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private theorem c_le (n : ℕ) : c n ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

private theorem not_cov_small {x : ℕ} (hx : x ≤ 2) : ¬ Cov x := by
  rintro ⟨m, h, -⟩
  have := S_mono (Nat.zero_le m)
  rw [S_zero] at this
  omega

private theorem window_end_lt (m : ℕ) : 2 * S m + L m < 2 * S (m + 1) := by
  have h₁ := two_mul_L_le m
  have h₂ := L_pos m
  rw [S_succ]
  omega

private theorem not_cov_gap {m x : ℕ} (h₁ : 2 * S m + L m < x) (h₂ : x ≤ 2 * S (m + 1)) :
    ¬ Cov x := by
  rintro ⟨m', h₁', h₂'⟩
  rcases lt_trichotomy m' m with h | rfl | h
  · have := window_end_lt m'
    have := S_mono (show m' + 1 ≤ m by omega)
    omega
  · omega
  · have := S_mono (show m + 1 ≤ m' by omega)
    omega

private theorem c_three : c 3 = 0 := by
  classical
  have h (x : ℕ) (hx : x ≤ 3) : c x = 0 := by
    induction x with
    | zero => rfl
    | succ x ih => rw [c_succ, ih (by omega), ite_eq_right (not_cov_small (by omega))]
  exact h 3 le_rfl

private theorem c_window (m t : ℕ) (ht : t ≤ L m) :
    c (2 * S m + 1 + t) = c (2 * S m + 1) + t := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← add_assoc, c_succ, ih (by omega), ite_eq_left ⟨m, by omega, by omega⟩]
    ring

private theorem c_gap (m t : ℕ) (ht : 2 * S m + L m + 1 + t ≤ 2 * S (m + 1) + 1) :
    c (2 * S m + L m + 1 + t) = c (2 * S m + L m + 1) := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← add_assoc, c_succ, ih (by omega),
      ite_eq_right (not_cov_gap (m := m) (by omega) (by omega))]
    rfl

private theorem c_start (m : ℕ) : c (2 * S m + 1) = P m := by
  induction m with
  | zero => rw [S_zero]; exact c_three
  | succ m ih =>
    have hw := c_window m (L m) le_rfl
    have hlt := window_end_lt m
    have hg := c_gap m (2 * S (m + 1) + 1 - (2 * S m + L m + 1)) (by omega)
    rw [show 2 * S m + L m + 1 + (2 * S (m + 1) + 1 - (2 * S m + L m + 1)) =
      2 * S (m + 1) + 1 by omega] at hg
    rw [hg, show 2 * S m + L m + 1 = 2 * S m + 1 + L m by ring, hw, ih, P_succ, S_eq]

private theorem complexity_one : wordFactorComplexity kimberlingWord 1 = 2 := by
  have h : InfiniteWord.factorSet kimberlingWord 1 = Set.univ := by
    refine Set.eq_univ_of_forall fun u => ?_
    have hu : u = fun _ => u 0 := funext fun j => by rw [Subsingleton.elim j 0]
    cases h0 : u 0
    · refine ⟨2, ?_⟩
      rw [hu, h0]
      funext j
      rw [InfiniteWord.factor_apply, Subsingleton.elim j 0]
      decide
    · refine ⟨0, ?_⟩
      rw [hu, h0]
      funext j
      rw [InfiniteWord.factor_apply, Subsingleton.elim j 0]
      decide
  rw [wordFactorComplexity, h, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp

/-- The complexity is `1 + n + c(n)`. -/
private theorem complexity_eq (n : ℕ) : wordFactorComplexity kimberlingWord n = 1 + n + c n := by
  classical
  induction n with
  | zero => rw [wordFactorComplexity_zero]; rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [complexity_one, zero_add, c_succ, ite_eq_right (not_cov_small (by omega))]
      rfl
    · have hrs : (rightSpecialFactors kimberlingWord n).ncard = if Cov n then 2 else 1 :=
        rightSpecialFactors_kimberlingWord_ncard n
      rw [wordFactorComplexity_succ_eq_add_rightSpecial _ _ hn, ih, hrs, c_succ]
      split_ifs <;> omega

/-- The ratio `ρ(n) / n`. -/
private noncomputable def f (n : ℕ) : ℝ := (wordFactorComplexity kimberlingWord n : ℝ) / n

/-- The start `2 S_m + 1` of the `m`-th window. -/
private def s (m : ℕ) : ℕ := 2 * S m + 1

/-- The end `2 S_m + K_m + 1` of the `m`-th window. -/
private def e (m : ℕ) : ℕ := 2 * S m + L m + 1

private theorem s_lt_succ (m : ℕ) : s m < s (m + 1) := by
  have := window_end_lt m
  simp only [s]
  omega

private theorem s_strictMono : StrictMono s := strictMono_nat_of_lt_succ s_lt_succ

private theorem le_e (m : ℕ) : m ≤ e m := by
  have : m ≤ s m := s_strictMono.id_le m
  simp only [s, e] at *
  omega

/-- On a window, `ρ(n) = 2 n - (P_m + 2 K_m)`. -/
private theorem complexity_window {m n : ℕ} (h₁ : s m ≤ n) (h₂ : n ≤ e m) :
    (wordFactorComplexity kimberlingWord n : ℝ) = 2 * n - (P m + 2 * L m) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h₁
  have ht : t ≤ L m := by simp only [s, e] at h₂; omega
  rw [complexity_eq, s, c_window m t ht, c_start, S_eq]
  push_cast
  ring

/-- On a gap, `ρ(n) = n + (1 + S_m)`. -/
private theorem complexity_gap {m n : ℕ} (h₁ : e m ≤ n) (h₂ : n ≤ s (m + 1)) :
    (wordFactorComplexity kimberlingWord n : ℝ) = n + (1 + S m) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h₁
  have ht : 2 * S m + L m + 1 + t ≤ 2 * S (m + 1) + 1 := by simpa only [e, s] using h₂
  rw [complexity_eq, e, c_gap m t ht,
    show 2 * S m + L m + 1 = 2 * S m + 1 + L m by ring, c_window m (L m) le_rfl, c_start,
    S_eq]
  push_cast
  ring

private theorem s_pos (m : ℕ) : (0 : ℝ) < s m := by exact_mod_cast Nat.succ_pos _

private theorem e_pos (m : ℕ) : (0 : ℝ) < e m := by exact_mod_cast Nat.succ_pos _

private theorem s_le_e (m : ℕ) : s m ≤ e m := by simp only [s, e]; omega

private theorem e_le_s (m : ℕ) : e m ≤ s (m + 1) := by
  have := window_end_lt m
  simp only [s, e]
  omega

/-- On the block `s m ≤ n ≤ s (m + 1)`, the ratio is at most its value at the window end and
at least its value at one of the two window starts. -/
private theorem block_bounds {m n : ℕ} (h₁ : s m ≤ n) (h₂ : n ≤ s (m + 1)) :
    f n ≤ f (e m) ∧ (f (s m) ≤ f n ∨ f (s (m + 1)) ≤ f n) := by
  have hn : (0 : ℝ) < n := lt_of_lt_of_le (s_pos m) (by exact_mod_cast h₁)
  rcases le_total n (e m) with h | h
  · -- On the window, `f = 2 - D / n` with `D = P_m + 2 K_m`.
    have hD : (0 : ℝ) ≤ P m + 2 * L m := by positivity
    have hf (k : ℕ) (hk₁ : s m ≤ k) (hk₂ : k ≤ e m) (hk : (0 : ℝ) < k) :
        f k = 2 - (P m + 2 * L m) / k := by
      rw [f, complexity_window hk₁ hk₂]
      field_simp
    rw [hf n h₁ h hn, hf (e m) (s_le_e m) le_rfl (e_pos m), hf (s m) le_rfl (s_le_e m) (s_pos m)]
    refine ⟨?_, Or.inl ?_⟩
    · have : (P m + 2 * L m : ℝ) / e m ≤ (P m + 2 * L m) / n :=
        div_le_div_of_nonneg_left hD hn (by exact_mod_cast h)
      linarith
    · have : (P m + 2 * L m : ℝ) / n ≤ (P m + 2 * L m) / s m :=
        div_le_div_of_nonneg_left hD (s_pos m) (by exact_mod_cast h₁)
      linarith
  · -- On the gap, `f = 1 + E / n` with `E = 1 + S_m`.
    have hE : (0 : ℝ) ≤ 1 + S m := by positivity
    have hf (k : ℕ) (hk₁ : e m ≤ k) (hk₂ : k ≤ s (m + 1)) (hk : (0 : ℝ) < k) :
        f k = 1 + (1 + S m) / k := by
      rw [f, complexity_gap hk₁ hk₂]
      field_simp
    rw [hf n h h₂ hn, hf (e m) le_rfl (e_le_s m) (e_pos m),
      hf (s (m + 1)) (e_le_s m) le_rfl (s_pos _)]
    refine ⟨?_, Or.inr ?_⟩
    · have : (1 + S m : ℝ) / n ≤ (1 + S m) / e m :=
        div_le_div_of_nonneg_left hE (e_pos m) (by exact_mod_cast h)
      linarith
    · have : (1 + S m : ℝ) / s (m + 1) ≤ (1 + S m) / n :=
        div_le_div_of_nonneg_left hE hn (by exact_mod_cast h₂)
      linarith

/-- Every length from `s M` on lies in a block `s m ≤ n ≤ s (m + 1)` with `M ≤ m`. -/
private theorem exists_block {M n : ℕ} (hn : s M ≤ n) :
    ∃ m, M ≤ m ∧ s m ≤ n ∧ n ≤ s (m + 1) := by
  classical
  have hle : n + 1 ≤ s (n + 1) := s_strictMono.id_le (n + 1)
  have hex : ∃ m, n < s (m + 1) := ⟨n, by omega⟩
  refine ⟨Nat.find hex, ?_, ?_, (Nat.find_spec hex).le⟩
  · have h := Nat.find_spec hex
    have : s M < s (Nat.find hex + 1) := hn.trans_lt h
    have := s_strictMono.lt_iff_lt.mp this
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]
      exact (s_strictMono.monotone (Nat.zero_le M)).trans hn
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      have h' : ¬ n < s (k + 1) := Nat.find_min hex (show k < Nat.find hex by omega)
      rw [hk]
      exact not_lt.mp h'

private theorem one_le_f {n : ℕ} (hn : 1 ≤ n) : 1 ≤ f n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [f, le_div_iff₀ hn', one_mul, complexity_eq]
  push_cast
  have : (0 : ℝ) ≤ c n := Nat.cast_nonneg _
  linarith

private theorem f_le_three {n : ℕ} (hn : 1 ≤ n) : f n ≤ 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [f, div_le_iff₀ hn', complexity_eq]
  have := c_le n
  have : (c n : ℝ) ≤ n := by exact_mod_cast this
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  linarith

/-! ### Limits along the window ends and starts -/

/-- The ratio `K_{m+1} / K_m`. -/
private noncomputable def r (m : ℕ) : ℝ := (L (m + 1) : ℝ) / L m

private theorem L_pos' (m : ℕ) : (0 : ℝ) < L m := by exact_mod_cast L_pos m

private theorem two_le_r (m : ℕ) : 2 ≤ r m := by
  rw [r, le_div_iff₀ (L_pos' m)]
  exact_mod_cast two_mul_L_le m

private theorem r_succ (m : ℕ) : r (m + 1) = 2 + 2 / r m := by
  have h : (L (m + 2) : ℝ) = 2 * L (m + 1) + 2 * L m := by
    exact_mod_cast length_kimberlingBlock_add_two m
  have h₁ := L_pos' m
  have h₂ := L_pos' (m + 1)
  rw [r, r, h]
  field_simp

private theorem two_div_one_add_sqrt_three : 2 / (1 + √3) = √3 - 1 := by
  rw [div_eq_iff (by positivity)]
  linear_combination (-1 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

private theorem abs_r_sub_le (m : ℕ) : |r m - (1 + √3)| ≤ (1 / 2) ^ m * |r 0 - (1 + √3)| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hr := two_le_r m
    have hl : 2 < 1 + √3 := by
      have : (1 : ℝ) < √3 := by
        rw [show (1 : ℝ) = √1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hr0 : 0 < r m := by linarith
    have heq : r (m + 1) - (1 + √3) = 2 * ((1 + √3) - r m) / (r m * (1 + √3)) := by
      have h₁ : r (m + 1) - (1 + √3) = 2 / r m - 2 / (1 + √3) := by
        rw [r_succ, two_div_one_add_sqrt_three]
        ring
      rw [h₁, div_sub_div _ _ hr0.ne' (by positivity)]
      ring
    have hpos : 0 < r m * (1 + √3) := by positivity
    rw [heq, abs_div, abs_mul, abs_of_pos hpos, abs_of_pos two_pos, abs_sub_comm]
    calc 2 * |r m - (1 + √3)| / (r m * (1 + √3)) ≤ |r m - (1 + √3)| / 2 := by
          rw [div_le_div_iff₀ hpos two_pos]
          have h4 : 4 ≤ r m * (1 + √3) := by nlinarith
          have := mul_le_mul_of_nonneg_left h4 (abs_nonneg (r m - (1 + √3)))
          linarith
      _ ≤ (1 / 2) ^ m * |r 0 - (1 + √3)| / 2 := by gcongr
      _ = (1 / 2) ^ (m + 1) * |r 0 - (1 + √3)| := by ring

private theorem tendsto_r : Tendsto r atTop (𝓝 (1 + √3)) := by
  have h₀ : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m * |r 0 - (1 + √3)|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const |r 0 - (1 + √3)|
  have hc : Tendsto (fun _ : ℕ => (1 + √3 : ℝ)) atTop (𝓝 (1 + √3)) := tendsto_const_nhds
  have hlo := hc.sub h₀
  have hhi := hc.add h₀
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun m => ?_) (fun m => ?_)
  · have := (abs_le.mp (abs_r_sub_le m)).1
    simp only
    linarith
  · have := (abs_le.mp (abs_r_sub_le m)).2
    simp only
    linarith

private theorem tendsto_inv_L : Tendsto (fun m => 1 / (L m : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun m => (L m : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun m => by exact_mod_cast two_pow_le_length_kimberlingBlock m)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  refine h.inv_tendsto_atTop.congr fun m => ?_
  simp

private theorem three_mul_S' (m : ℕ) : 3 * (S m : ℝ) = L (m + 1) + 2 * L m - 2 := by
  have := three_mul_S m
  have : (3 * S m + 2 : ℝ) = L (m + 1) + 2 * L m := by exact_mod_cast this
  linarith

private theorem f_e (m : ℕ) : f (e m) = 3 * (r m + 3) / (2 * r m + 7 - 1 / L m) := by
  have hl : (1 : ℝ) ≤ L m := by exact_mod_cast L_pos m
  have hl0 : (L m : ℝ) ≠ 0 := by positivity
  have hR : (2 : ℝ) * L m ≤ L (m + 1) := by exact_mod_cast two_mul_L_le m
  have hS : (S m : ℝ) = (L (m + 1) + 2 * L m - 2) / 3 := by linarith [three_mul_S' m]
  have he : (e m : ℝ) = (2 * L (m + 1) + 7 * L m - 1) / 3 := by
    simp only [e]
    push_cast
    rw [hS]
    ring
  have hρ : (wordFactorComplexity kimberlingWord (e m) : ℝ) = L (m + 1) + 3 * L m := by
    rw [complexity_gap le_rfl (e_le_s m), he, hS]
    ring
  have hd₁ : (2 * L (m + 1) + 7 * L m - 1 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < 2 * L (m + 1) + 7 * L m - 1 := by linarith
    exact this.ne'
  have hd₂ : (2 * (L (m + 1) / L m) + 7 - 1 / L m : ℝ) ≠ 0 := by
    have h₁ : (2 : ℝ) ≤ L (m + 1) / L m := by rw [le_div_iff₀ (by linarith)]; linarith
    have h₂ : (1 : ℝ) / L m ≤ 1 := by rw [div_le_one (by linarith)]; exact hl
    have : (0 : ℝ) < 2 * (L (m + 1) / L m) + 7 - 1 / L m := by linarith
    exact this.ne'
  rw [f, hρ, he, r]
  field_simp

private theorem f_s (m : ℕ) : f (s m) = 3 * (r m + 1) / (2 * r m + 4 - 1 / L m) := by
  have hl : (1 : ℝ) ≤ L m := by exact_mod_cast L_pos m
  have hl0 : (L m : ℝ) ≠ 0 := by positivity
  have hR : (2 : ℝ) * L m ≤ L (m + 1) := by exact_mod_cast two_mul_L_le m
  have hS : (S m : ℝ) = (L (m + 1) + 2 * L m - 2) / 3 := by linarith [three_mul_S' m]
  have hP : (P m : ℝ) = S m - L m := by
    have : (S m : ℝ) = P m + L m := by exact_mod_cast S_eq m
    linarith
  have hs : (s m : ℝ) = (2 * L (m + 1) + 4 * L m - 1) / 3 := by
    simp only [s]
    push_cast
    rw [hS]
    ring
  have hρ : (wordFactorComplexity kimberlingWord (s m) : ℝ) = L (m + 1) + L m := by
    rw [complexity_window le_rfl (s_le_e m), hs, hP, hS]
    ring
  have hd₁ : (2 * L (m + 1) + 4 * L m - 1 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < 2 * L (m + 1) + 4 * L m - 1 := by linarith
    exact this.ne'
  have hd₂ : (2 * (L (m + 1) / L m) + 4 - 1 / L m : ℝ) ≠ 0 := by
    have h₁ : (2 : ℝ) ≤ L (m + 1) / L m := by rw [le_div_iff₀ (by linarith)]; linarith
    have h₂ : (1 : ℝ) / L m ≤ 1 := by rw [div_le_one (by linarith)]; exact hl
    have : (0 : ℝ) < 2 * (L (m + 1) / L m) + 4 - 1 / L m := by linarith
    exact this.ne'
  rw [f, hρ, hs, r]
  field_simp

private theorem tendsto_f_e : Tendsto (fun m => f (e m)) atTop (𝓝 ((30 + √3) / 23)) := by
  have hden : (2 * (1 + √3) + 7 - 0 : ℝ) ≠ 0 := by
    have := Real.sqrt_nonneg 3
    have : (0 : ℝ) < 2 * (1 + √3) + 7 - 0 := by linarith
    exact this.ne'
  have h := ((tendsto_r.add_const 3).const_mul 3).div
    (((tendsto_r.const_mul 2).add_const 7).sub tendsto_inv_L) hden
  have hv : 3 * (1 + √3 + 3) / (2 * (1 + √3) + 7 - 0) = (30 + √3) / 23 := by
    rw [div_eq_div_iff hden (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [hv] at h
  exact h.congr fun m => (f_e m).symm

private theorem tendsto_f_s : Tendsto (fun m => f (s m)) atTop (𝓝 ((3 + √3) / 4)) := by
  have hden : (2 * (1 + √3) + 4 - 0 : ℝ) ≠ 0 := by
    have := Real.sqrt_nonneg 3
    have : (0 : ℝ) < 2 * (1 + √3) + 4 - 0 := by linarith
    exact this.ne'
  have h := ((tendsto_r.add_const 1).const_mul 3).div
    (((tendsto_r.const_mul 2).add_const 4).sub tendsto_inv_L) hden
  have hv : 3 * (1 + √3 + 1) / (2 * (1 + √3) + 4 - 0) = (3 + √3) / 4 := by
    rw [div_eq_div_iff hden (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [hv] at h
  exact h.congr fun m => (f_s m).symm

private theorem limsup_f : limsup f atTop = (30 + √3) / 23 := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨3, eventually_map.2 ((eventually_ge_atTop 1).mono fun n hn => f_le_three hn)⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop f :=
    isCoboundedUnder_le_of_eventually_le atTop
      ((eventually_ge_atTop 1).mono fun n hn => one_le_f hn)
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => limsup_le_of_le hcobdd ?_
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (tendsto_f_e.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε)))
    refine eventually_atTop.2 ⟨s M, fun n hn => ?_⟩
    obtain ⟨m, hMm, h₁, h₂⟩ := exists_block hn
    exact (block_bounds h₁ h₂).1.trans (hM m hMm)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hfr : ∃ᶠ n in atTop, (30 + √3) / 23 - ε ≤ f n := by
      rw [frequently_atTop]
      intro N
      obtain ⟨m, hm₁, hm₂⟩ := ((tendsto_f_e.eventually
        (le_mem_nhds (sub_lt_self _ hε))).and
          ((tendsto_atTop_mono le_e tendsto_id).eventually_ge_atTop N)).exists
      exact ⟨e m, hm₂, hm₁⟩
    have := le_limsup_of_frequently_le hfr hbdd
    linarith

private theorem liminf_f : liminf f atTop = (3 + √3) / 4 := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨1, eventually_map.2 ((eventually_ge_atTop 1).mono fun n hn => one_le_f hn)⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop f :=
    isCoboundedUnder_ge_of_eventually_le atTop
      ((eventually_ge_atTop 1).mono fun n hn => f_le_three hn)
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => liminf_le_of_frequently_le ?_ hbdd
    rw [frequently_atTop]
    intro N
    obtain ⟨m, hm₁, hm₂⟩ := ((tendsto_f_s.eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hε))).and
        (s_strictMono.tendsto_atTop.eventually_ge_atTop N)).exists
    exact ⟨s m, hm₂, hm₁⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (tendsto_f_s.eventually (le_mem_nhds (sub_lt_self _ hε)))
    have h : ∀ᶠ n in atTop, (3 + √3) / 4 - ε ≤ f n := by
      refine eventually_atTop.2 ⟨s M, fun n hn => ?_⟩
      obtain ⟨m, hMm, h₁, h₂⟩ := exists_block hn
      rcases (block_bounds h₁ h₂).2 with h | h
      · exact (hM m hMm).trans h
      · exact (hM (m + 1) (by omega)).trans h
    have := le_liminf_of_le hcobdd h
    linarith

end limsup_liminf_wordFactorComplexity_kimberlingWord

open limsup_liminf_wordFactorComplexity_kimberlingWord

@[expose] public section

/-- **Factor complexity of Kimberling's word.** Let $\rho(n)$ be the factor complexity of
Kimberling's word $k$, the number of distinct factors of $k$ of length $n$. Then, as $n \to \infty$
over the natural numbers, $\limsup \rho(n)/n = (30 + \sqrt{3})/23$ and
$\liminf \rho(n)/n = (3 + \sqrt{3})/4$.

Source: Jeffrey Shallit, *Proof of Irvine's Conjecture via Mechanized Guessing*, INTEGERS 24
(2024), Article A51, Corollary 1 (`integers-2024-A51-cor-1`). -/
public theorem limsup_liminf_wordFactorComplexity_kimberlingWord :
    limsup (fun n : ℕ ↦ (wordFactorComplexity kimberlingWord n : ℝ) / n) atTop =
        (30 + √3) / 23 ∧
      liminf (fun n : ℕ ↦ (wordFactorComplexity kimberlingWord n : ℝ) / n) atTop =
        (3 + √3) / 4 :=
  ⟨limsup_f, liminf_f⟩

end

end MetaMathlibExt
