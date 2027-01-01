/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.DominantBlock
public import MathlibExt.Combinatorics.Erdos625.RoundedGibbs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Real Filter Topology

private noncomputable abbrev X (n : ℕ) := log n
private noncomputable abbrev A (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev d : ℝ := 2 / log 2
private noncomputable abbrev c : ℝ := log 2 / 2
private theorem dp : 0 < d := div_pos (by norm_num) (log_pos (by norm_num))
private theorem cp : 0 < c := half_pos (log_pos (by norm_num))
private theorem cd : c * d = 1 := by dsimp only [c, d]; field_simp
private theorem xtop : Tendsto X atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem width_small (M : ℝ) (hM : 0 < M) : ∀ᶠ n : ℕ in atTop,
    M * ((retainedWidth n : ℝ) + 1) ≤ X n := by
  have hy := Real.tendsto_sqrt_atTop.comp xtop
  filter_upwards [hy.eventually_ge_atTop (10 * M), hy.eventually_ge_atTop 1] with n h1 h2
  change 10 * M ≤ sqrt (X n) at h1
  change 1 ≤ sqrt (X n) at h2
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 8 * sqrt (X n) by positivity)
  change (retainedWidth n : ℝ) < _ at hceil
  have he := sq_sqrt (log_natCast_nonneg n)
  nlinarith only [mul_le_mul_of_nonneg_right h1 (sqrt_nonneg (X n)),
    mul_le_mul_of_nonneg_left h2 hM.le, mul_lt_mul_of_pos_left hceil hM, he]

private theorem geometry : ∀ᶠ n : ℕ in atTop,
    (A n : ℝ) + 1 ≤ d * X n ∧ d * X n - A n + retainedWidth n ≤ X n / 20 ∧
      3 * log (A n) ≤ X n / 16384 ∧
      1048576 * ((retainedWidth n : ℝ) + 1) ≤ A n := by
  obtain ⟨B, hB, hscale⟩ := alpha_scale_control
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hd : 2 ≤ d := (le_div_iff₀ h2).mpr (by linarith [Real.log_two_lt_d9])
  have hd' : d ≤ 4 := (div_le_iff₀ h2).mpr (by linarith [Real.log_two_gt_d9])
  have hsmall := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp xtop
  have hY := tendsto_log_atTop.comp xtop
  have hr := hsmall.eventually_lt_const (show 0 < 1 / (40 * B) by positivity)
  have hr' := hsmall.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 100000)
  filter_upwards [hscale, width_small 1048576 (by norm_num), hr, hr',
    xtop.eventually_ge_atTop 1000000, hY.eventually_ge_atTop 4,
    alphaFloor_tendsto.eventually_ge_atTop 1] with n h hw hr hr' hx hy ha
  change 1000000 ≤ X n at hx
  change 4 ≤ log (X n) at hy
  have hxp : 0 < X n := by linarith
  change log (X n) / X n < _ at hr hr'
  have hgap : d * X n - (A n : ℝ) ≤ B * log (X n) := by linarith only [(abs_le.mp h.2.2.1).1]
  have hA : (A n : ℝ) ≤ 8 * X n := by
    nlinarith only [h.2.2.2.2, mul_le_mul_of_nonneg_right hd' hxp.le]
  have hAlo : X n ≤ (A n : ℝ) := by
    nlinarith only [h.2.2.2.1, mul_le_mul_of_nonneg_right hd hxp.le]
  have hlogA := log_le_log (by exact_mod_cast ha : (0 : ℝ) < A n) hA
  rw [log_mul (by norm_num) hxp.ne'] at hlogA
  have hlog8 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
  have hα : 0 ≤ alphaReal n := by
    by_contra! h; have he := Nat.floor_eq_zero.mpr (show alphaReal n < 1 by linarith); omega
  have hf := Nat.floor_le hα
  change (A n : ℝ) ≤ d * (X n - log (d * X n) + 1) + 1 at hf
  have hlog := log_le_log hxp (show X n ≤ d * X n by
    nlinarith [mul_le_mul_of_nonneg_right hd hxp.le])
  have hBsmall : B * log (X n) ≤ X n / 40 := by
    calc
      _ ≤ B * (1 / (40 * B) * X n) := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hxp).mp hr).le hB.le
      _ = _ := by field_simp
  refine ⟨?_, ?_, ?_, hw.trans hAlo⟩
  · nlinarith only [hf, hd, mul_le_mul_of_nonneg_left (hy.trans hlog) dp.le]
  · nlinarith only [hw, hgap, hBsmall, Nat.cast_nonneg (α := ℝ) (retainedWidth n)]
  · linarith only [hlogA, hlog8, (div_lt_iff₀ hxp).mp hr', hx]

/-- **The retained deficit window is sublinear in the block cutoff.** For every positive real
$M$, eventually $M(1+\lceil8\sqrt{\log n}\rceil)\le\lfloor\alpha_0(n)\rfloor$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§5, proof of Proposition 4.3)][heckelPanagiotou2024],
for the ordinary planted-partition argument.
The retained window and the quantitative layer estimates are chosen here. -/
public theorem retainedWidth_sublinear {M : ℝ} (hM : 0 < M) : ∀ᶠ n : ℕ in atTop,
    M * ((retainedWidth n : ℝ) + 1) ≤ ⌊alphaReal n⌋₊ := by
  obtain ⟨_, _, h⟩ := alpha_scale_control
  filter_upwards [h, width_small M hM] with n h hW
  have hd : 2 ≤ d := (le_div_iff₀ (log_pos (by norm_num))).mpr (by linarith [log_two_lt_d9])
  apply hW.trans
  nlinarith only [h.2.2.2.1, mul_le_mul_of_nonneg_right hd (log_natCast_nonneg n)]

private theorem base_exponent {n u : ℕ} (hn : 0 < X n) (hu : 0 < u) (hua : u ≤ A n)
    (hlo : A n - retainedWidth n ≤ u) (ha : (A n : ℝ) + 1 ≤ d * X n)
    (hf : d * X n - A n + retainedWidth n ≤ X n / 20) :
    (u : ℝ) * (X n - log u + 1 - c * (u - 1 : ℝ)) ≤
      ((A n : ℝ) - u + 1 + 1 / 20) * X n := by
  have hp : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hdu := mul_pos dp hn
  have he : c * (alphaReal n - 1) = X n - log (d * X n) + 1 := by
    change c * (d * _ + 1 - 1) = _
    rw [add_sub_cancel_right, ← mul_assoc, cd, one_mul]
  have hlog := log_le_sub_one_of_pos (div_pos hdu hp)
  rw [log_div hdu.ne' hp.ne'] at hlog
  have h1 := mul_le_mul_of_nonneg_right hlog hp.le
  simp only [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h1
  have huA : (u : ℝ) ≤ A n := by exact_mod_cast hua
  have hcu : c * u ≤ X n := by
    calc
      _ ≤ c * (d * X n) := mul_le_mul_of_nonneg_left (by linarith only [ha, huA]) cp.le
      _ = _ := by rw [← mul_assoc, cd, one_mul]
  have hfl := Nat.lt_floor_add_one (alphaReal n)
  have hdiff : (A n : ℝ) ≤ u + (retainedWidth n : ℝ) := by
    exact_mod_cast (show A n ≤ u + retainedWidth n by omega)
  have htop : 0 ≤ (A n : ℝ) + 1 - u := by linarith only [huA]
  have he' := congrArg (fun x : ℝ => x * u) he
  have h2 := mul_le_mul_of_nonneg_left hfl.le (mul_nonneg cp.le hp.le)
  change c * u * alphaReal n ≤ c * u * ((A n : ℝ) + 1) at h2
  nlinarith only [h1, hdiff, hf, he', h2, mul_le_mul_of_nonneg_right hcu htop]

private theorem layer_exp_bound {n a u z : ℕ} (hn : 0 < n) (hz : 0 < z)
    (hzu : z ≤ u) (hua : u ≤ a) :
    let q := u - z
    (n.choose z : ℝ) * (z*a).choose q * (2 ^ (q+1).choose 2 / 2 ^ u.choose 2) ≤
      exp (u * (X n - log u + 1 - c * (u - 1 : ℝ)) +
        q * (3 * log a - X n + c * (q + 1 : ℝ))) := by
  intro q
  have hrn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrz : 0 < (z : ℝ) := Nat.cast_pos.mpr hz
  have hru : 0 < (u : ℝ) := Nat.cast_pos.mpr (hz.trans_le hzu)
  have hra : 0 < (a : ℝ) := Nat.cast_pos.mpr ((hz.trans_le hzu).trans_le hua)
  have hbin := Nat.choose_le_pow_div (α := ℝ) z n
  have hbin' : ((z * a).choose q : ℝ) ≤ ((z : ℝ) * a)^q := by exact_mod_cast Nat.choose_le_pow _ q
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hbin hbin' (by positivity) (by positivity))
    (by positivity : 0 ≤ (2 : ℝ) ^ (q+1).choose 2 / 2 ^ u.choose 2)).trans ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow, log_mul hrz.ne' hra.ne']
  have hq : (q : ℝ) = u - (z : ℝ) := Nat.cast_sub hzu
  have hratio := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hru hrz)) hrz.le
  rw [log_div hru.ne' hrz.ne'] at hratio
  simp only [sub_mul, div_mul_cancel₀ _ hrz.ne', one_mul] at hratio
  have hF := Stirling.le_log_factorial_stirling hz.ne'
  have hpi := log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)
  have hlogu := log_le_log hru (Nat.cast_le.mpr hua)
  have hlogz := log_le_log hrz (Nat.cast_le.mpr (hzu.trans hua))
  have hqM := mul_le_mul_of_nonneg_right (add_le_add hlogu hlogz)
    (Nat.cast_nonneg (α := ℝ) q)
  simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
  dsimp only [X,c]
  rw [hq] at hqM ⊢
  nlinarith only [hF, hpi, log_natCast_nonneg z, hqM, hratio]

/-- **Decay of a test-set layer meeting many blocks.** Write $a=\lfloor\alpha_0(n)\rfloor$ and
$w=\lceil8\sqrt{\log n}\rceil$. For all large $n$, let $a-w\le u\le a$, $0<z\le u$ and
$q=u-z$. If $a\le2048z$ and $q\ge2(a-u)+2$, then
$\binom nz\binom{za}q2^{\binom{q+1}2-\binom u2}\le n^{-1/4}$. This upper bound on the
conditional first moment is uniform in the set size and the number of occupied blocks.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§5, proof of Proposition 4.3)][heckelPanagiotou2024],
for the ordinary planted-partition argument.
The retained window and the quantitative layer estimates are chosen here. -/
public theorem dense_layer_decay : ∀ᶠ n : ℕ in atTop,
    let a := ⌊alphaReal n⌋₊
    ∀ u z : ℕ, a - retainedWidth n ≤ u → u ≤ a → 0 < z → a ≤ 2048 * z →
      z + 2 * (a - u) + 2 ≤ u →
      (n.choose z : ℝ) * (z * a).choose (u - z) *
        (2 ^ (u - z + 1).choose 2 / 2 ^ u.choose 2) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  filter_upwards [geometry, alphaFloor_tendsto.eventually_ge_atTop 1048576,
    xtop.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hg hbig hx hn
  intro a u z hlo hua hz hzbig hbad
  let q := u - z
  have hzu : z ≤ u := by omega
  have hu : 0 < u := hz.trans_le hzu
  have hx' : 0 < X n := zero_lt_one.trans_le hx
  have hqr : (q : ℝ) = u - (z : ℝ) := Nat.cast_sub hzu
  have hbase := base_exponent hx' hu hua hlo hg.1 hg.2.1
  have hcap : c * ((a : ℝ) + 1) ≤ X n := by
    calc
      _ ≤ c * (d * X n) := mul_le_mul_of_nonneg_left hg.1 cp.le
      _ = _ := by rw [← mul_assoc, cd, one_mul]
  change 1048576 ≤ a at hbig
  have hlog : 3 * log a ≤ X n / 16384 := hg.2.2.1
  apply (layer_exp_bound hn hz hzu hua).trans
  rw [rpow_def_of_pos (by exact_mod_cast hn : (0 : ℝ) < n), exp_le_exp]
  change _ + (q : ℝ) * _ ≤ X n * _
  by_cases hsmall : 8 * (q + 1) ≤ a + 1
  · have h8 : 8 * ((q : ℝ) + 1) ≤ (a : ℝ) + 1 := by exact_mod_cast hsmall
    have ht : 3 * log a - X n + c * ((q : ℝ) + 1) ≤ -3 / 4 * X n := by
      nlinarith only [hg.2.2.1, mul_le_mul_of_nonneg_left h8 cp.le, hcap, hx']
    have h2 : 2 * ((a : ℝ) - u + 1) ≤ q := by
      rw [← Nat.cast_sub hua]; exact_mod_cast (show 2 * (a - u + 1) ≤ q by dsimp [q]; omega)
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by dsimp [q]; omega)
    nlinarith only [hbase, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg q),
      mul_le_mul_of_nonneg_right h2 hx'.le, mul_le_mul_of_nonneg_right hq2 hx'.le, hx']
  · have hqhi : 4096 * ((q : ℝ) + 1) ≤ 4095 * ((a : ℝ) + 1) := by
      exact_mod_cast (show 4096 * (q + 1) ≤ 4095 * (a + 1) by dsimp [q]; omega)
    have ht : 3 * log a - X n + c * ((q : ℝ) + 1) ≤ -(3/16384) * X n := by
      nlinarith only [hg.2.2.1, mul_le_mul_of_nonneg_left hqhi cp.le, hcap]
    have h16 : (a : ℝ) ≤ 16 * q := by exact_mod_cast (show a ≤ 16 * q by omega)
    have hiw : (a : ℝ) - u ≤ retainedWidth n := by
      rw [← Nat.cast_sub hua]; exact_mod_cast (show a - u ≤ retainedWidth n by omega)
    have hfrac : 65536 * ((a : ℝ) - u + 1) ≤ q := by linarith only [hiw, hg.2.2.2, h16]
    have hq2 : (4096 : ℝ) ≤ q := by exact_mod_cast (show 4096 ≤ q by omega)
    nlinarith only [hbase, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg q),
      mul_le_mul_of_nonneg_right hfrac hx'.le, mul_le_mul_of_nonneg_right hq2 hx'.le, hx']

end SimpleGraph.BoundedColoring
