/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.ScrambledMarking
public import MathlibExt.Combinatorics.Erdos625.PhaseLower
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real Filter Topology

private noncomputable abbrev X (n : ℕ) := log n
private noncomputable abbrev A (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev bN (n : ℕ) := A n - retainedWidth n
private noncomputable abbrev c : ℝ := log 2 / 2
private noncomputable abbrev d : ℝ := 2 / log 2
private theorem X_top : Tendsto X atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
private theorem poly_dom (k : ℕ) {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop, X n ^ k ≤ (n : ℝ)^e := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop (k : ℝ) he).eventuallyLE
  filter_upwards [h, X_top.eventually_ge_atTop 0] with n hb hx
  simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hx _),
    abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] using hb

private theorem size_scales : ∀ᶠ n : ℕ in atTop, 100 ≤ X n ∧ 4 ≤ retainedWidth n ∧
    (A n : ℝ) ≤ 8 * X n ∧ (A n : ℝ) ≤ d * X n ∧ (A n : ℝ) ≤ alphaReal n ∧
    (199 / 100 : ℝ) * X n ≤ (bN n : ℝ) * log 2 := by
  obtain ⟨C, hC, hscale⟩ := alpha_scale_control
  have hsmall := X_top.eventually (Real.isLittleO_log_id_atTop.bound
    (show 0 < 1 / (1000 * C) by positivity))
  filter_upwards [hscale, hsmall, retainedWidth_sublinear (by norm_num : (0 : ℝ) < 10000),
    X_top.eventually_ge_atTop 100, (tendsto_log_atTop.comp X_top).eventually_ge_atTop 4,
    alphaFloor_tendsto.eventually_ge_atTop 2] with n hs hlog hw hX hXX hA
  have hx : 0 < X n := by linarith
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hd : 2 ≤ d := (le_div_iff₀ h2).mpr (by linarith [log_two_lt_d9])
  have hd' : d ≤ 4 := (div_le_iff₀ h2).mpr (by linarith [log_two_gt_d9])
  have he : d * log 2 = 2 := div_mul_cancel₀ _ h2.ne'
  have h8 : (A n : ℝ) ≤ 8 * X n := by
    nlinarith only [hs.2.2.2.2, mul_le_mul_of_nonneg_right hd' hx.le]
  have hXd : 0 < d * X n := mul_pos (by linarith) hx
  have hL : 0 ≤ log (X n) := by linarith [hs.1]
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hL, abs_of_pos hx] at hlog
  have hlog' : C * log (X n) ≤ X n / 1000 := calc
    _ ≤ C * (1 / (1000 * C) * X n) := mul_le_mul_of_nonneg_left hlog hC.le
    _ = _ := by field_simp
  change 2 ≤ A n at hA
  have halpha : 0 ≤ alphaReal n :=
    (Nat.pos_of_floor_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hA)).le
  have hfloor : (A n : ℝ) ≤ alphaReal n := Nat.floor_le halpha
  have hf : (A n : ℝ) ≤ d * X n := by
    have hLg : 4 ≤ log (d * X n) :=
      hXX.trans (log_le_log hx (le_mul_of_one_le_left hx.le (by linarith)))
    dsimp only [alphaReal] at hfloor
    nlinarith only [hfloor, mul_le_mul_of_nonneg_left hLg (show 0 ≤ d by linarith), hd]
  have hwa : retainedWidth n ≤ A n := by
    exact_mod_cast (show (retainedWidth n : ℝ) ≤ A n by linarith)
  have hb : (bN n : ℝ) = A n - (retainedWidth n : ℝ) := Nat.cast_sub hwa
  have hnear : d * X n - X n / 1000 ≤ A n := by linarith only [(abs_le.mp hs.2.2.1).1, hlog']
  have hwidth : 4 ≤ retainedWidth n := by
    have hp := Nat.le_ceil (8 * sqrt (X n))
    have h1 : 1 ≤ sqrt (X n) := by simpa using sqrt_le_sqrt (by linarith : 1 ≤ X n)
    change _ ≤ (retainedWidth n : ℝ) at hp
    exact_mod_cast (show (4 : ℝ) ≤ retainedWidth n by linarith)
  refine ⟨hX, hwidth, h8, hf, hfloor, ?_⟩
  rw [hb]
  have hw' : (retainedWidth n : ℝ) ≤ X n / 1000 := by linarith only [hw, h8]
  have hlo : d * X n - X n / 500 ≤ A n - (retainedWidth n : ℝ) := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hlo h2.le, congrArg (· * X n) he,
    mul_le_mul_of_nonneg_right (show log 2 ≤ 1 by linarith [log_two_lt_d9]) hx.le, hx]

/-- **Power of two at the lower edge of the retained window.** For all sufficiently large $n$,
if $u\ge\lfloor\alpha_0(n)\rfloor-\lceil8\sqrt{\log n}\rceil$, then $2^u\ge n^{199/100}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale. -/
public theorem retained_window_power : ∀ᶠ n : ℕ in atTop, ∀ u : ℕ,
    ⌊alphaReal n⌋₊ - retainedWidth n ≤ u → (n : ℝ) ^ (199 / 100 : ℝ) ≤ (2 : ℝ) ^ u := by
  filter_upwards [size_scales, eventually_ge_atTop 1] with n hs hn
  intro u hu
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [rpow_def_of_pos hn', ← exp_log (by positivity : (0 : ℝ) < (2 : ℝ)^u), log_pow, exp_le_exp]
  calc
    _ = (199 / 100 : ℝ) * X n := mul_comm ..
    _ ≤ _ := hs.2.2.2.2.2.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (log_nonneg (by norm_num)))

private theorem log_mean_lower {n t : ℕ} (hn : 0 < n) (ht : 8 * t ≤ n) :
    (t : ℝ) * (X n - log t + 1 - c * (t - 1 : ℝ) - 1/7) - (1 + log t) ≤ log (setMean n t) := by
  have hfit : t ≤ n := by omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfac : (0 : ℝ) < t.factorial := Nat.cast_pos.mpr t.factorial_pos
  have hc : (0 : ℝ) < n.choose t := Nat.cast_pos.mpr (Nat.choose_pos hfit)
  have hbase : 7/8 * (n : ℝ) ≤ ((n + 1 - t : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : t ≤ n + 1), Nat.cast_add, Nat.cast_one]
    linarith only [show (8 : ℝ) * t ≤ n by exact_mod_cast ht]
  have hpow := (pow_le_pow_left₀ (by positivity) hbase t).trans
    (show (((n + 1 - t : ℕ) : ℝ)^t) ≤ n.descFactorial t by
      exact_mod_cast Nat.pow_sub_le_descFactorial n t)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hpow
  have hlog := log_le_log (by positivity) hpow
  rw [log_pow, log_mul (by norm_num) hn'.ne', log_mul hfac.ne' hc.ne'] at hlog
  have h78 : -(1/7 : ℝ) ≤ log (7/8 : ℝ) := by
    rw [show (7/8 : ℝ) = (8/7)⁻¹ by norm_num, log_inv]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8/7)]
  rw [setMean, log_div hc.ne' (by positivity), log_pow, Nat.cast_choose_two]
  dsimp only [X, c]
  nlinarith only [hlog, (factorial_log_remainder t).2,
    mul_le_mul_of_nonneg_left h78 (Nat.cast_nonneg (α := ℝ) t)]

private theorem mu_lower_low : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ (21 / 20 : ℝ) ≤ setMean n (A n - 2) := by
  have hsmall := X_top.eventually (Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1/20))
  filter_upwards [size_scales, hsmall, poly_dom 2 (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop 1, alphaFloor_tendsto.eventually_ge_atTop 4] with n hs hsmall hx2 hn hA
  change 4 ≤ A n at hA
  let t := A n - 2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 < X n := by linarith [hs.1]
  have ht : 0 < t := by dsimp [t]; omega
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hwt : bN n ≤ t := Nat.sub_le_sub_left (by have hh := hs.2.1; omega) _
  have he : (t : ℝ) = A n - (2 : ℝ) := by dsimp [t]; rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hd : d ≤ 4 := (div_le_iff₀ h2).mpr (by linarith [log_two_gt_d9])
  have htd : (t : ℝ) ≤ d * X n := by linarith only [he, hs.2.2.2.1]
  have ht4 := htd.trans (mul_le_mul_of_nonneg_right hd hx.le)
  rw [rpow_one] at hx2
  have hfit : 8 * t ≤ n := by
    have hquad := mul_le_mul_of_nonneg_right hs.1 hx.le
    exact_mod_cast (show (8 : ℝ) * t ≤ n by nlinarith only [ht4, hx2, hquad, hx])
  have hlt : 1 + log t ≤ X n / 5 := by
    have hh := log_le_log ht' ht4
    rw [log_mul (by norm_num) hx.ne'] at hh
    have hlog : 0 ≤ log (X n) := log_nonneg (by linarith [hs.1])
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_pos hx] at hsmall
    linarith only [hsmall, hh, hs.1, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hα : c * (alphaReal n - 1) = X n - log (d * X n) + 1 := by
    unfold alphaReal; change c * (d * _ + 1 - 1) = _
    rw [add_sub_cancel_right, ← mul_assoc, show c * d = 1 by dsimp [c,d]; field_simp, one_mul]
  have hcost : log 2 ≤ X n - log t + 1 - c * ((t : ℝ) - 1) := by
    have hshift := mul_le_mul_of_nonneg_left hs.2.2.2.2.1 (show 0 ≤ c from (half_pos h2).le)
    dsimp only [c] at hα hshift ⊢
    nlinarith only [hα, hshift, log_le_log ht' htd, congrArg (· * log 2) he]
  have hlarge := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hwt) h2.le
  have hμ : 0 < setMean n t :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  rw [← log_le_log_iff (rpow_pos_of_pos hn' _) hμ, log_rpow hn']
  apply le_trans _ (log_mean_lower hn hfit)
  nlinarith only [mul_le_mul_of_nonneg_left hcost ht'.le, hs.2.2.2.2.2, hlarge, ht4, hlt, hx]

/-- **Independent-set mean for the largest allowed class in both phases.** For all sufficiently
large $n$, the maximum class size $a$ one below the phase cutoff satisfies $\mu_a\ge n^{21/20}$.
This holds along all integers, including when the cutoff is lowered by one.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale.
The bounds here use the two phase-dependent cutoffs in the independent-edge model. -/
public theorem phase_top_set_mean : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ (21/20 : ℝ) ≤ setMean n (phaseCap n - 1) := by
  filter_upwards [mu_lower_low] with n h
  unfold phaseCap; dsimp only; split_ifs with he
  · exact he
  · simpa only [Nat.sub_sub, Nat.reduceAdd] using h

private theorem adjacent_decay : ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, bN n ≤ t →
    n ^ (99/100 : ℝ) * setMean n (t + 1) ≤ setMean n t := by
  filter_upwards [retained_window_power, eventually_ge_atTop 1] with n hp hn
  intro t ht
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ (u : ℕ) : 0 ≤ setMean n u := by unfold setMean; positivity
  have hrate : (n : ℝ) ^ (99/100 : ℝ) * n = n ^ (199/100 : ℝ) := by
    rw [← rpow_add_one hn'.ne']; norm_num
  apply le_of_mul_le_mul_right _ hn'
  calc
    _ = (n : ℝ) ^ (199/100 : ℝ) * setMean n (t + 1) := by rw [← hrate]; ring
    _ ≤ (2 : ℝ) ^ t * setMean n (t + 1) := mul_le_mul_of_nonneg_right (hp t ht) (hμ _)
    _ ≤ setMean n (t + 1) * (t + 1 : ℕ) * 2 ^ t := by
      rw [mul_comm ((2 : ℝ)^t)]
      gcongr
      exact le_mul_of_one_le_right (hμ _) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le t))
    _ ≤ setMean n t * n := by
      rw [setMean_succ]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n t)) (hμ _)

private theorem smaller_means : ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, bN n ≤ u → u < phaseCap n - 1 →
    (n : ℝ) ^ (51/25 : ℝ) ≤ setMean n u := by
  filter_upwards [adjacent_decay, phase_top_set_mean, eventually_ge_atTop 1] with n h htop hn
  intro u hu hlt
  let a := phaseCap n - 1
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have mono {t : ℕ} (ht : u ≤ t) : setMean n t ≤ setMean n u := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      have hnμ : 0 ≤ setMean n (t+1) := by unfold setMean; positivity
      exact (le_mul_of_one_le_left hnμ (one_le_rpow hn' (by norm_num : (0 : ℝ) ≤ 99/100))).trans
        ((h t (hu.trans ht)).trans ih)
  change u < a at hlt
  have ha : a - 1 + 1 = a := by omega
  have hlast := h (a - 1) (hu.trans (by omega))
  rw [ha] at hlast
  calc
    _ = (n : ℝ) ^ (99/100 : ℝ) * n ^ (21/20 : ℝ) := by rw [← rpow_add hn0]; norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_left htop (rpow_nonneg hn0.le _)).trans
      (hlast.trans (mono (by omega)))

/-- **Sum of the common-class rates below the largest size.** For all sufficiently large $n$,
let $t$ be one below the phase cutoff and $b=\lfloor\alpha_0(n)\rfloor-\lceil8\sqrt{\log n}\rceil$.
For every profile $m$ of at most $n$ classes of sizes in $[b,t]$, the sum of $m_u^2/\mu_u$ over
sizes $u<t$ is at most $n^{-1/25}$. Thus only $m_t^2/\mu_t$ can contribute a nonvanishing rate.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale.
The bounds here use the two phase-dependent cutoffs in the independent-edge model. -/
public theorem common_subtop_rates : ∀ᶠ n : ℕ in atTop, let t := phaseCap n - 1
    ∀ m : Multiset ℕ, m.card ≤ n → (∀ u ∈ m, ⌊alphaReal n⌋₊ - retainedWidth n ≤ u ∧ u ≤ t) →
      (∑ u ∈ m.toFinset.erase t, (m.count u : ℝ)^2 / setMean n u) ≤ (n : ℝ) ^ (-1/25 : ℝ) := by
  filter_upwards [smaller_means, eventually_ge_atTop 1] with n h hn
  intro t m hcard hs
  let T := m.toFinset.erase t
  let N := (n : ℝ) ^ (51/25 : ℝ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hN : 0 < N := rpow_pos_of_pos hn' _
  have one (u : ℕ) (hu : u ∈ T) : (m.count u : ℝ)^2 / setMean n u ≤ m.count u * (n : ℝ) / N := by
    have hm := Multiset.mem_toFinset.mp (mem_of_mem_erase hu)
    have hμ := h u (hs u hm).1 (lt_of_le_of_ne (hs u hm).2 (ne_of_mem_erase hu))
    apply div_le_div₀ (by positivity) _ hN hμ
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((Multiset.count_le_card u m).trans hcard))
      (Nat.cast_nonneg _)
  have he := (sum_le_sum_of_subset (erase_subset t m.toFinset) (f := fun u => m.count u)).trans_eq
    (Multiset.sum_count_eq_card (fun _ hu => Multiset.mem_toFinset.mpr hu))
  apply (sum_le_sum one).trans
  rw [← sum_div, ← sum_mul, ← Nat.cast_sum]
  calc
    _ ≤ (n : ℝ) * n / N := by gcongr; exact_mod_cast he.trans hcard
    _ = _ := by
      rw [← sq, show (n : ℝ)^2 = (n : ℝ) ^ (2 : ℝ) from (rpow_natCast ..).symm]
      dsimp only [N]; rw [← rpow_sub hn']; norm_num

/-- **Scrambled sum of common-profile coefficients in both phases.** For all sufficiently large
$n$ take $t$ one below the phase cutoff and put
$b=\lfloor\alpha_0(n)\rfloor-\lceil8\sqrt{\log n}\rceil$.
Let $m$ be a positive profile of total mass and class count at most $n$, with sizes in $[b,t]$.
For any finite set of distinct subprofiles $l$ with $(\sum l)(\log n)^3\le n$, the sum of
$B(l,m-l)^2/(2^{|l|}M(n,l))$ is at most $\exp(m_t^2/\mu_t+n^{-1/25})$.
This is the sum of the common-block factors in the master bound, not the entire pair sum.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
The bounds here use the two phase-dependent cutoffs in the independent-edge model. -/
public theorem scrambled_common_profile_sum : ∀ᶠ n : ℕ in atTop, let t := phaseCap n - 1
    ∀ (m : Multiset ℕ) (L : Finset (Multiset ℕ)), m.sum ≤ n → m.card ≤ n → 0 ∉ m →
      (∀ u ∈ m, ⌊alphaReal n⌋₊ - retainedWidth n ≤ u ∧ u ≤ t) →
      (∀ l ∈ L, l ≤ m ∧ (l.sum : ℝ) * (log n)^3 ≤ n) →
      (∑ l ∈ L, (profileMarkings l (m - l) : ℝ)^2 / (2^l.card * profileMean n l)) ≤
        exp ((m.count t : ℝ)^2 / setMean n t + n ^ (-1/25 : ℝ)) := by
  filter_upwards [common_subtop_rates, size_scales, eventually_ge_atTop 1] with n hr hg hn
  intro t m L hfit hsize h0 hs hL
  have ht : t ≤ A n := by dsimp only [t, phaseCap, A]; split_ifs <;> omega
  have ht' : (t : ℝ) ≤ 8 * X n := (Nat.cast_le.mpr ht).trans hg.2.2.1
  have hb (l : Multiset ℕ) (hl : l ∈ L) : l ≤ m ∧ 2 * t * l.sum ≤ n := by
    obtain ⟨hle, hmass⟩ := hL l hl
    have hx : 16 ≤ X n ^ 2 := by nlinarith only [hg.1, sq_nonneg (X n - 1)]
    have h3 : 2 * (t : ℝ) ≤ X n ^ 3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ X n by linarith [hg.1]), ht']
    refine ⟨hle, ?_⟩
    exact_mod_cast (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) l.sum)).trans
      (by simpa only [X, mul_comm] using hmass : X n ^ 3 * l.sum ≤ n)
  apply (dilute_common_sum m L hn hfit h0 (fun u hu => (hs u hu).2) hb).trans
  apply exp_le_exp.mpr
  let f (u : ℕ) := (m.count u : ℝ)^2 / setMean n u
  have off := hr m hsize hs
  by_cases hm : t ∈ m.toFinset
  · rw [← add_sum_erase _ f hm]; exact add_le_add le_rfl off
  · rw [erase_eq_of_notMem hm] at off
    exact off.trans (le_add_of_nonneg_left (by dsimp [setMean]; positivity))

/-- **Scales for the three residual overlap sizes.** For large $n$ put
$A=\lfloor\alpha_0(n)\rfloor$,
$w=\lceil8\sqrt{\log n}\rceil$, $b=A-w$ and $t$ one below the phase cutoff. Then $t\le8\log n$,
$2(t+1)^3 2^{2w+2}\le n^{1/10}$, and $(t+1)^5\le n^{1/100}$. For every $b-1\le x<t$ the
mean $\mu_x$ is at least $n^{51/25}$. The extra size $b-1$ allows a residual intersection which
omits one vertex of a smallest block.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale.
The bounds here use the two phase-dependent cutoffs in the independent-edge model. -/
public theorem residual_activity_scales : ∀ᶠ n : ℕ in atTop, let t := phaseCap n - 1
    let w := retainedWidth n
    let b := ⌊alphaReal n⌋₊ - w
    (t : ℝ) ≤ 8 * log n ∧ 2 * ((t : ℝ)+1)^3 * (2 : ℝ)^(2*w+2) ≤ n^(1/10 : ℝ) ∧
    ((t : ℝ)+1)^5 ≤ n^(1/100 : ℝ) ∧ ∀ x : ℕ, b - 1 ≤ x → x < t → n^(51/25 : ℝ) ≤ setMean n x := by
  have hgrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/200)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [size_scales, smaller_means, retained_window_power,
    retainedWidth_sublinear (by norm_num : (0 : ℝ) < 10000), hgrow.eventually_ge_atTop (9^5),
    poly_dom 5 (by norm_num : (0 : ℝ) < 1/200), alphaFloor_tendsto.eventually_ge_atTop 10,
    eventually_ge_atTop 2] with n hs hμ hpow hw hn9 hpoly hA hn
  intro t w b
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 := zero_lt_one.trans_le hn1
  have ht : t ≤ A n := by dsimp only [t,phaseCap,A]; split_ifs <;> omega
  have ht' := (Nat.cast_le (α := ℝ)).mpr ht |>.trans hs.2.2.1
  have hw' : 4 ≤ w := hs.2.1
  change 10 ≤ A n at hA
  have hbt : b < t := by dsimp only [b,t,phaseCap,A,w] at *; split_ifs <;> omega
  have hX : 1 ≤ X n := by linarith [hs.1]
  have hplus : (t : ℝ) + 1 ≤ 9 * X n := by linarith
  change (9:ℝ)^5 ≤ (n : ℝ) ^ (1/200 : ℝ) at hn9
  have h5 : ((t : ℝ)+1)^5 ≤ (n : ℝ)^(1/100 : ℝ) := calc
    _ ≤ (9 * X n)^5 := pow_le_pow_left₀ (by positivity) hplus 5
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul hn9 hpoly (by positivity) (by positivity)).trans_eq
        (by rw [← rpow_add hn0]; norm_num)
  refine ⟨ht', ?_, h5, ?_⟩
  · have h3 : ((t : ℝ)+1)^3 ≤ n^(1/100 : ℝ) :=
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) t] : 1 ≤ (t : ℝ)+1)
        (by decide : 3 ≤ 5)).trans h5
    have he : (2 : ℝ) * 2^(2*w+2) ≤ (n : ℝ) ^ (9/100 : ℝ) := by
      rw [← pow_succ', ← exp_log (by positivity : (0 : ℝ) < (2 : ℝ)^(_+1)), log_pow,
        rpow_def_of_pos hn0, exp_le_exp]; push_cast
      have hW : (2 : ℝ)*w+3 ≤ 9/100 * X n := by
        change 10000 * ((w : ℝ)+1) ≤ A n at hw; linarith only [hw, hs.2.2.1, hs.1]
      nlinarith only [hW, mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
        (show 0 ≤ (2 : ℝ)*w+3 by positivity)]
    calc
      _ = ((t : ℝ)+1)^3 * (2 * (2 : ℝ)^(2*w+2)) := by ring
      _ ≤ _ := (mul_le_mul h3 he (by positivity) (by positivity)).trans_eq
        (by rw [← rpow_add hn0]; norm_num)
  · intro x hx hxt
    by_cases hb : b ≤ x
    · exact hμ x hb hxt
    · have he : x + 1 = b := by omega
      apply (hμ b le_rfl hbt).trans
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hpow' := hpow b le_rfl
      have hnx : (n : ℝ) ≤ 2^b :=
        (Real.self_le_rpow_of_one_le hn1 (by norm_num : (1 : ℝ) ≤ 199/100)).trans hpow'
      have hge : 2 ≤ x+1 := by
        change 10000 * ((w : ℝ)+1) ≤ A n at hw
        have hh : 10000 * (w+1) ≤ A n := by exact_mod_cast hw
        change x+1 = A n - w at he; omega
      have hnμ : 0 ≤ setMean n b := by unfold setMean; positivity
      apply le_of_mul_le_mul_right _ hn0
      calc
        _ ≤ setMean n b * (2 : ℝ)^b := mul_le_mul_of_nonneg_left hnx hnμ
        _ ≤ setMean n (x+1) * (x+1 : ℕ) * 2^x := by
          rw [← he, pow_succ]; push_cast
          have hnμ' : 0 ≤ setMean n (x + 1) := he ▸ hnμ
          have hge' : (2 : ℝ) ≤ (x : ℝ) + 1 := by exact_mod_cast hge
          have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge' hnμ')
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) x)
          nlinarith only [hh]
        _ ≤ _ := by
          rw [setMean_succ]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n x))
            (by unfold setMean; positivity)

private theorem tilted_rate_scale : ∀ᶠ n : ℕ in atTop, let t := phaseCap n - 1
    ∀ m : Multiset ℕ, m.card ≤ n → (∀ u ∈ m, bN n ≤ u ∧ u ≤ t) →
    (∑ u ∈ m.toFinset, ((m.count u : ℝ)^2 / setMean n u) * exp (1/400 * u)) ≤
      n ^ (97/100 : ℝ) := by
  filter_upwards [residual_activity_scales, phase_top_set_mean, eventually_ge_atTop 1]
    with n hs hμ hn
  intro t m hcard hm
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  let N := (n : ℝ) ^ (21/20 : ℝ)
  let C := (n : ℝ) ^ (1/50 : ℝ) / N
  have hN : 0 < N := rpow_pos_of_pos hn0 _
  have one (u : ℕ) (hu : u ∈ m.toFinset) :
      ((m.count u : ℝ)^2 / setMean n u) * exp (1/400 * u) ≤ (m.count u : ℝ) * n * C := by
    obtain ⟨hl, ht⟩ := hm _ (Multiset.mem_toFinset.mp hu)
    have hmean : N ≤ setMean n u := by
      obtain he | he := lt_or_eq_of_le ht
      · exact (rpow_le_rpow_of_exponent_le hn1 (by norm_num : (21/20 : ℝ) ≤ 51/25)).trans
          (hs.2.2.2 u ((Nat.sub_le _ 1).trans hl) he)
      · exact he ▸ hμ
    have hexp : exp (1/400 * u) ≤ (n : ℝ)^(1/50 : ℝ) := by
      rw [rpow_def_of_pos hn0, exp_le_exp]
      linarith only [((Nat.cast_le (α := ℝ)).mpr ht).trans hs.1]
    have hcount : (m.count u : ℝ) ≤ n := Nat.cast_le.mpr ((Multiset.count_le_card u m).trans hcard)
    have hh := div_le_div₀ (show 0 ≤ (m.count u : ℝ) * n by positivity)
      (show (m.count u : ℝ)^2 ≤ m.count u * (n : ℝ) by rw [sq]; gcongr) hN hmean
    apply (mul_le_mul hh hexp (exp_pos _).le (by positivity)).trans_eq
    dsimp only [C]; ring
  apply (sum_le_sum one).trans
  rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, Multiset.sum_count_eq_card (by simp)]
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hn0.le
  apply (mul_le_mul_of_nonneg_right h (by dsimp [C,N]; positivity)).trans_eq
  dsimp only [C, N]
  rw [← sq, ← rpow_natCast _ 2, ← mul_div_assoc, ← rpow_add hn0, ← rpow_sub hn0]; norm_num

/-- **Ordinary common-profile surplus at the small end of the middle range.** For every sufficiently
large $n$, let $b$ be the lower edge of the retained window and $t$ the phase-dependent maximum.
For every feasible split $m=l+r$ of at most $n$ classes in $[b,t]$, with positive common sizes
and common volume $v=\sum l$ satisfying $n\le v(\log n)^3$ and $10000v\le n$, one has
$M(n,l)\ge B(l,r)^2\exp(v/1000)$. Both constants are absolute and the bound holds in both phases.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.5–3.6)][heckelPanagiotou2024],
for small partial profiles of ordinary colorings.
The bounds here use the two phase-dependent cutoffs in the independent-edge model. -/
public theorem small_middle_partial_profile : ∀ᶠ n : ℕ in atTop, ∀ l r : Multiset ℕ,
    (l + r).sum ≤ n → (l + r).card ≤ n → 0 ∉ l → (∀ u ∈ l + r,
      ⌊alphaReal n⌋₊ - retainedWidth n ≤ u ∧ u ≤ phaseCap n - 1) →
    (n : ℝ) ≤ l.sum * (log n) ^ 3 → 10000 * l.sum ≤ n →
    exp ((l.sum : ℝ) / 1000) * (profileMarkings l r : ℝ) ^ 2 ≤ profileMean n l := by
  have hbig := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tilted_rate_scale, poly_dom 3 (by norm_num : (0 : ℝ) < 2/100),
    hbig.eventually_ge_atTop 1000, eventually_ge_atTop 1] with n hr hcube hnum hn
  intro l r hf hcard h0 hs hlo hhi
  let v := (l.sum : ℝ)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hX : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
  have hpos : 0 ≤ profileMean n l := by unfold profileMean profileMeanOn; positivity
  have ht : exp (-(1/2000 : ℝ)) * n ≤ n - v := by
    have hh := add_one_le_exp (1/2000 : ℝ)
    have he : exp (-(1/2000 : ℝ)) ≤ 2000/2001 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; norm_num; linarith
    have hv : (10000 : ℝ) * v ≤ n := by dsimp only [v]; exact_mod_cast hhi
    linarith only [mul_le_mul_of_nonneg_right he hn0.le, hv, hn0]
  have h := tilted_common_bound l r h0 hf (1/2000) (1/400) ht
  have hscale := hr (l+r) hcard hs
  change 1000 ≤ (n : ℝ)^(1/100 : ℝ) at hnum
  have hpoly : (n : ℝ) ^ (97/100 : ℝ) * (1000 * (log n)^3) ≤ n := calc
    _ ≤ (n : ℝ)^(97/100 : ℝ) * ((n : ℝ)^(1/100 : ℝ) * (n : ℝ)^(2/100 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hnum hcube (pow_nonneg hX _) (by positivity))
        (rpow_nonneg hn0.le _)
    _ = _ := by rw [← rpow_add hn0, ← rpow_add hn0]; norm_num
  have hx : 0 < log (n : ℝ) := by
    have hh : (1 : ℝ) < n := by
      by_contra! hle
      have he := Real.rpow_le_one hn0.le hle (by norm_num : (0 : ℝ) ≤ 1/100)
      linarith
    exact log_pos hh
  have hv : (n : ℝ) ^ (97/100 : ℝ) ≤ v / 1000 := by
    apply le_of_mul_le_mul_right _ (pow_pos hx 3)
    dsimp only [v]; nlinarith only [hpoly, hlo]
  apply le_of_mul_le_mul_right _ (exp_pos (v / 1000))
  have h₁ := h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hscale.trans hv)) hpos)
  convert h₁ using 1
  rw [mul_right_comm, ← exp_add]; dsimp [v]; congr 2; ring

private theorem small_loglog (C : ℝ) {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    C * log (X n) + 2 ≤ ε * X n := by
  have hc : 0 < ε / (2 * (|C| + 1)) := by positivity
  filter_upwards [X_top.eventually (Real.isLittleO_log_id_atTop.bound hc),
    X_top.eventually_ge_atTop 1, X_top.eventually_ge_atTop (4/ε)] with n hs hX hX'
  have hY := log_nonneg hX
  simp only [id_eq, norm_eq_abs, abs_of_nonneg hY, abs_of_nonneg (zero_le_one.trans hX)] at hs
  have h := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ |C|+1)
  rw [← mul_assoc, show (|C|+1)*(ε/(2*(|C|+1))) = ε/2 by field_simp] at h
  nlinarith only [h, (div_le_iff₀ he).mp hX', mul_le_mul_of_nonneg_right (le_abs_self C) hY, hY]

/-- **Distance from the real cutoff in the selected phase.** If $t$ is one less than the
phase-dependent cutoff on $n$ vertices, eventually $\alpha_0(n)-t\ge1049/1000$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.3–3.6)][heckelPanagiotou2024],
for ordinary partial-profile means.
The bounds here use the two phase-dependent cutoffs in the independent-edge model. -/
public theorem phase_cutoff_distance : ∀ᶠ n : ℕ in atTop,
    (1049/1000 : ℝ) ≤ alphaReal n - (phaseCap n - 1 : ℕ) := by
  obtain ⟨C, hC, hsc⟩ := alpha_scale_control
  filter_upwards [hsc, small_loglog C (by norm_num : (0 : ℝ) < 1/1000), size_scales,
    phase_top_set_mean, alphaFloor_tendsto.eventually_ge_atTop 4, eventually_ge_atTop 2]
    with n ha her hg hμ hA hn
  let t := phaseCap n - 1
  change 4 ≤ A n at hA
  have hb : A n - 2 ≤ t ∧ t ≤ A n := by dsimp only [t, phaseCap, A]; split_ifs <;> omega
  have ht : 0 < t := by omega
  have ht' := Nat.cast_pos (α := ℝ) |>.mpr ht
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx := log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hc := half_pos h2
  have hd : 0 < d := div_pos (by norm_num) h2
  have htd : (t : ℝ) ≤ d * X n := (Nat.cast_le.mpr hb.2).trans hg.2.2.2.1
  have hα : 0 ≤ alphaReal n - t := sub_nonneg.mpr ((Nat.cast_le.mpr hb.2).trans hg.2.2.2.2.1)
  have hdiff : d * X n - t ≤ X n / 1000 := by
    have hb' : (A n : ℝ) - 2 ≤ t := by
      linarith only [show (A n : ℝ) ≤ (t : ℝ) + 2 by exact_mod_cast (show A n ≤ t + 2 by omega)]
    linarith only [(abs_le.mp ha.2.2.1).1, her, hb']
  have hlog := log_le_sub_one_of_pos (div_pos (mul_pos hd hx) ht')
  rw [log_div (mul_pos hd hx).ne' ht'.ne'] at hlog
  have hrem := mul_le_mul_of_nonneg_right hlog ht'.le
  simp only [sub_mul, div_mul_cancel₀ _ ht'.ne', one_mul] at hrem
  have he : c * (alphaReal n - 1) = X n - log (d * X n) + 1 := by
    dsimp only [alphaReal]; change c * (d * _ + 1 - 1) = _
    rw [add_sub_cancel_right, ← mul_assoc, show c * d = 1 by dsimp [c,d]; field_simp, one_mul]
  have htμ := hμ.trans (setMean_le_exp (Nat.cast_pos.mp hn0) ht)
  rw [rpow_def_of_pos hn0, exp_le_exp] at htμ
  change X n * (21/20) ≤ (t : ℝ) * (X n + 1 - log t - c * ((t : ℝ)-1)) at htμ
  have htc : (t : ℝ)*c ≤ X n := calc
    _ ≤ d * X n * c := mul_le_mul_of_nonneg_right htd hc.le
    _ = _ := by dsimp [c,d]; field_simp
  apply le_of_mul_le_mul_right _ hx
  nlinarith only [htμ, hrem, hdiff, congrArg (fun y => (t : ℝ) * y) he,
    mul_le_mul_of_nonneg_right htc hα]

private theorem crossing_approx {j : ℕ} (hj : j ≤ 2) {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 0 < k → k ≤ threshold n (A n - j) → meanCenter n ≤ n / (k : ℝ) + ε := by
  obtain ⟨C, _, h⟩ := threshold_location_rate hj
  filter_upwards [h, small_loglog C he, X_top.eventually_gt_atTop 0] with n hm hs hx
  intro k hk hkK
  have hρ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_pos.mpr hk)
    (Nat.cast_le.mpr hkK)
  have hE : C * log (X n) / X n ≤ ε := (div_le_iff₀ hx).mpr (by linarith)
  linarith only [(abs_le.mp hm.2).1, hE, hρ]

/-- **Mean deficit below the active crossing.** For every $\varepsilon>0$, for all large $n$,
if $1\le k\le K$, the chromatic crossing at the phase cutoff, then
$\alpha_0(n)-1-2/\log2\le n/k+\varepsilon$. Also $t-n/k\le2839/1000$, where $t$ is the
maximum class size one below the phase cutoff.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024],
for the bounded first-moment crossing.
The bounds here use the two phase-dependent cutoffs in the independent-edge model. -/
public theorem below_crossing_mean_deficit {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    0 < k → k ≤ threshold n (phaseCap n) → meanCenter n ≤ n / (k : ℝ) + ε ∧
      ((phaseCap n - 1 : ℕ) : ℝ) - n / (k : ℝ) ≤ 2839 / 1000 := by
  let ξ := min ε (1/1000)
  have hp : 0 < ξ := lt_min he (by norm_num)
  filter_upwards [phase_cutoff_distance, crossing_approx (by decide : 0 ≤ 2) hp,
    crossing_approx (by decide : 1 ≤ 2) hp] with n hcut h₀ h₁
  intro k hk hK
  have hh : meanCenter n ≤ n / (k : ℝ) + ξ := by
    dsimp only [phaseCap] at hK; split_ifs at hK
    · apply h₀ _ hk; simpa only [A, Nat.sub_zero] using hK
    · exact h₁ _ hk hK
  refine ⟨hh.trans (add_le_add le_rfl (min_le_left ..)), ?_⟩
  have hd : (2 : ℝ)/log 2 ≤ 2886/1000 := (div_le_iff₀ (log_pos (by norm_num))).mpr
    (by linarith [log_two_gt_d9])
  dsimp only [meanCenter] at hh
  linarith only [hcut, hh, hd, (min_le_right ε (1/1000))]

/-- **Uniform errors for Stirling estimates in the retained window.** For every $e>0$,
eventually $1+\log n\le en$, $1\le ea$ for $a=\lfloor\alpha_0(n)\rfloor$, and every retained
size $a-w\le u\le a$ is positive and satisfies $0\le (2/\log2)\log n-u\le eu$,
$2\log a\le eu$, and $1\le eu$. All estimates hold along the full sequence of integers.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale. -/
public theorem retained_window_relative_errors {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
    let a := ⌊alphaReal n⌋₊
    0 < a ∧ 1 + log n ≤ e * n ∧ 1 ≤ e * a ∧ ∀ u : ℕ, a - retainedWidth n ≤ u → u ≤ a →
      0 < u ∧ 2 / log 2 * log n - u ≤ e * u ∧ (u : ℝ) ≤ 2 / log 2 * log n ∧
      2 * log a ≤ e * u ∧ 1 ≤ e * u := by
  obtain ⟨C, hC, hs⟩ := alpha_scale_control
  let na := tendsto_natCast_atTop_atTop (R := ℝ)
  have haT := na.comp alphaFloor_tendsto
  filter_upwards [hs, size_scales, small_loglog C (show 0 < e/4 by positivity),
    retainedWidth_le_alpha, retainedWidth_sublinear (show 0 < 4/e by positivity),
    na.eventually (isLittleO_log_id_atTop.bound (show 0 < e/2 by positivity)),
    haT.eventually (isLittleO_log_id_atTop.bound (show 0 < e/4 by positivity)),
    na.eventually_ge_atTop (2/e), haT.eventually_ge_atTop (2/e),
    alphaFloor_tendsto.eventually_ge_atTop 16] with n h g hc hw hw' hn ha hn' ha' h16
  intro a
  change 16 ≤ a at h16
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have ha0 : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  change ‖log (n : ℝ)‖ ≤ _ * ‖(n : ℝ)‖ at hn
  change ‖log (a : ℝ)‖ ≤ _ * ‖(a : ℝ)‖ at ha
  rw [norm_eq_abs, abs_of_nonneg (log_natCast_nonneg n), norm_eq_abs, abs_of_nonneg hn0] at hn
  rw [norm_eq_abs, abs_of_nonneg (log_natCast_nonneg a), norm_eq_abs, abs_of_nonneg ha0] at ha
  have heN := (div_le_iff₀ he).mp hn'
  change 2 / e ≤ (a : ℝ) at ha'
  have heA := (div_le_iff₀ he).mp ha'
  refine ⟨by omega, by linarith only [hn,heN], by linarith only [heA], ?_⟩
  intro u hu hu'
  have hau : a ≤ 2*u := by change 16 * retainedWidth n ≤ a at hw; omega
  have huR : (a : ℝ) ≤ 2 * u := by exact_mod_cast hau
  have hXX : X n ≤ (a : ℝ) := by
    have hd : 2 ≤ d := (le_div_iff₀ (log_pos (by norm_num))).mpr (by linarith [log_two_lt_d9])
    nlinarith only [h.2.2.2.1, mul_le_mul_of_nonneg_right hd (log_natCast_nonneg n)]
  rw [div_mul_eq_mul_div] at hw'
  have hew := (div_le_iff₀ he).mp hw'
  have hdiff : (a : ℝ) ≤ u + (retainedWidth n : ℝ) := by exact_mod_cast (show a ≤ u+_ by omega)
  have hh := mul_le_mul_of_nonneg_left huR he.le
  refine ⟨by omega, ?_, (Nat.cast_le.mpr hu').trans g.2.2.2.1, by linarith only [ha, hh],
    by linarith only [heA, hh]⟩
  nlinarith only [hc, (abs_le.mp h.2.2.1).1, hdiff, hew, hh,
    mul_le_mul_of_nonneg_left hXX he.le]

end SimpleGraph.BoundedColoring
