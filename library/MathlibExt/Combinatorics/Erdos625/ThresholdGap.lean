/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.ThresholdLocation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Filter Set Real Topology

private noncomputable abbrev X (n : ℕ) := log n
private noncomputable abbrev Y (n : ℕ) := log (X n)
private noncomputable abbrev aN (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev tN (j n : ℕ) := aN n - j
private noncomputable abbrev K (j n : ℕ) := threshold n (tN j n)
private noncomputable abbrev r (n k : ℕ) : ℝ := n / (k : ℝ)
private noncomputable abbrev T (n k : ℕ) : ℝ := aN n - r n k
private noncomputable abbrev d : ℝ := 2 / log 2
private theorem dp : 0 < d := div_pos (by norm_num) (log_pos (by norm_num))
private theorem Xtop : Tendsto X atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
private theorem Ysmall : Tendsto (fun n => Y n / X n) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Xtop
private theorem poly_small (p : ℕ) : Tendsto (fun n : ℕ => (X n) ^ p / n) atTop (𝓝 0) := by
  have hp := (isLittleO_log_rpow_rpow_atTop (p : ℝ)
    (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have h := hp.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, rpow_natCast, rpow_one, X] using h

private theorem posK {j : ℕ} (hj : j ≤ 2) : ∀ᶠ n in atTop, 0 < K j n := by
  obtain ⟨_, _, h⟩ := threshold_location_rate hj
  exact h.mono fun _ hn => hn.1

private theorem centered {j : ℕ} (hj : j ≤ 2) :
    Tendsto (fun n => meanCenter n - r n (K j n)) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := threshold_location_rate hj
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => C * (Y n / X n)) atTop (𝓝 0) by simpa using Ysmall.const_mul C)
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [h] with n hn
  simpa only [Function.comp_apply, abs_sub_comm (meanCenter n), mul_div_assoc] using hn.2

private theorem normK {j : ℕ} (hj : j ≤ 2) :
    Tendsto (fun n => (K j n : ℝ) * X n / n) atTop (𝓝 d⁻¹) := by
  have hlog : Tendsto (fun n => log (d * X n) / X n) atTop (𝓝 0) := by
    have h1 := (Xtop.const_div_atTop (log d)).add Ysmall
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [Xtop.eventually_gt_atTop 0] with n hn
    rw [log_mul dp.ne' hn.ne', add_div]
  have hmean : Tendsto (fun n => meanCenter n / X n) atTop (𝓝 d) := by
    have h1 := (tendsto_const_nhds (x := d)).sub (hlog.const_mul d)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Xtop.eventually_gt_atTop 0] with n hn
    dsimp only [meanCenter, alphaReal, X, d]
    field_simp [show log n ≠ 0 from hn.ne']; ring
  have hdel := (centered hj).mul Xtop.inv_tendsto_atTop
  have hlim := hmean.sub hdel
  rw [zero_mul, sub_zero] at hlim
  have hratio : Tendsto (fun n => r n (K j n) / X n) atTop (𝓝 d) := hlim.congr fun n => by
    simp only [Pi.inv_apply, sub_mul, div_eq_mul_inv]; ring
  refine (hratio.inv₀ dp.ne').congr fun n => ?_
  dsimp only [r]; simp only [inv_div, div_div_eq_mul_div]; ring

private theorem logpow_over_K {j : ℕ} (hj : j ≤ 2) (p : ℕ) :
    Tendsto (fun n => X n ^ p / (K j n : ℝ)) atTop (𝓝 0) := by
  have h := (poly_small (p + 1)).div (normK hj) (inv_ne_zero dp.ne')
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [posK hj, Xtop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hk hx hn
  change (X n ^ (p + 1) / n) / ((K j n : ℝ) * X n / n) = _
  rw [pow_succ]; field_simp

private theorem order_K {j : ℕ} (_hj : j ≤ 1) : ∀ᶠ n in atTop, K j n ≤ K (j + 1) n := by
  filter_upwards [alphaFloor_tendsto.eventually_gt_atTop (j + 1)] with n hn
  change j + 1 < aN n at hn
  have hp : 0 < tN (j + 1) n := Nat.sub_pos_of_lt hn
  have hp' : 0 < tN j n := Nat.sub_pos_of_lt (by omega : j < aN n)
  obtain ⟨_, he, _, _⟩ := threshold_first_crossing n hp
  apply (threshold_first_crossing n hp').2.2.1
  refine he.trans ?_
  unfold expected
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p h
    exact Finset.mem_sym_iff.mpr fun u hu => Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (Finset.mem_sym_iff.mp h u hu)).1, ((Finset.mem_Icc.mp
        (Finset.mem_sym_iff.mp h u hu)).2).trans (Nat.sub_le_sub_left (by omega) _)⟩
  · intro p _ _
    split <;> first | unfold profileMean profileMeanOn; positivity | exact le_rfl

private theorem normal_mean {j : ℕ} (hj : j ≤ 2) : ∀ᶠ n in atTop,
    2 ≤ K j n ∧ T n (K j n - 1) ∈ Icc (5 / 2 : ℝ) 5 ∧ T n (K j n) ∈ Icc (5 / 2 : ℝ) 5 := by
  have hx := Metric.tendsto_nhds.mp (centered hj) (1 / 32) (by norm_num)
  have hlarge := Metric.tendsto_nhds.mp (logpow_over_K hj 1) (1 / 256) (by norm_num)
  obtain ⟨_, _, hscale⟩ := alpha_scale_control
  filter_upwards [hx, hlarge, posK hj, hscale, alphaFloor_tendsto.eventually_ge_atTop 10] with
    n hloc hlog hpos hs hten
  let k := K j n
  let a := aN n
  have hk : 0 < (k : ℝ) := by exact_mod_cast hpos
  have he := div_mul_cancel₀ (n : ℝ) hk.ne'
  change r n k * k = n at he
  have hx1 : 1 ≤ X n := hs.2.1
  have hx0 : 0 < X n := by linarith
  rw [Real.dist_eq, sub_zero, abs_lt] at hloc hlog
  simp only [pow_one] at hlog
  have hm := (div_lt_iff₀ hk).mp hlog.2
  have hk2 : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ k by linarith)
  have hα : 0 ≤ alphaReal n := by
    by_contra! h
    have hh := Nat.floor_eq_zero.mpr (show alphaReal n < 1 by linarith); omega
  have hfl := Nat.floor_le hα
  have hfu := Nat.lt_floor_add_one (alphaReal n)
  have hd : d ≤ 3 := (div_le_iff₀ (log_pos (by norm_num))).mpr (by linarith [log_two_gt_d9])
  have hd' : 8 / 3 ≤ d := (le_div_iff₀ (log_pos (by norm_num))).mpr (by linarith [log_two_lt_d9])
  have hcen : 8 / 3 - 1 / 32 ≤ T n k ∧ T n k ≤ 4 + 1 / 32 := by
    change _ ≤ (a : ℝ) - r n k ∧ (a : ℝ) - r n k ≤ _
    change (a : ℝ) ≤ alphaReal n at hfl
    change alphaReal n < (a : ℝ) + 1 at hfu
    unfold meanCenter at hloc
    constructor <;> linarith only [hloc.1, hloc.2, hfl, hfu, hd, hd']
  have hr : r n k ≤ 6 * X n := by
    have h := hs.2.2.2.2
    change (a : ℝ) ≤ 2 * d * X n at h
    change _ ≤ (a : ℝ) - r n k ∧ (a : ℝ) - r n k ≤ _ at hcen
    nlinarith only [hcen.1, h, mul_le_mul_of_nonneg_right hd hx0.le]
  have hkm : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hmesh : r n (k - 1) - r n k = r n k / (k - 1 : ℕ) := by
    dsimp only [r]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hk1 : (k : ℝ) - 1 ≠ 0 := by
      have hh : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    field_simp [hk1, hk.ne']; ring
  have hmesh' : r n (k - 1) - r n k ≤ 1 / 16 := by
    rw [hmesh, div_le_iff₀ hkm, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    linarith only [hr, hm, hx1]
  have hmono : r n k ≤ r n (k - 1) := div_le_div_of_nonneg_left (Nat.cast_nonneg n) hkm
    (by exact_mod_cast Nat.sub_le k 1)
  change _ ≤ (a : ℝ) - r n k ∧ (a : ℝ) - r n k ≤ _ at hcen
  refine ⟨hk2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [T] <;>
    linarith only [hcen.1, hcen.2, hmesh', hmono]

/-- **Cost of changing the cutoff at the actual first crossing.** For $j=0,1$, put
$a=\lfloor\alpha_0(n)\rfloor$, $x=\alpha_0(n)-a$, and $K=K_j(n)$, the first unordered
first-moment crossing at size cutoff $a-j$. The difference between
$(L(n,K,a-j)-L(n,K,a-j-1))/K$ and $C_j(x)$ tends to zero along every integer $n$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024],
for the bounded first-moment crossing.
The quantitative crossing comparisons for the cutoffs used here are derived in this proof. -/
public theorem threshold_cutoff_cost {j : ℕ} (hj : j ≤ 1) :
    Tendsto (fun n : ℕ => let a := ⌊alphaReal n⌋₊; let k := threshold n (a - j)
      (saddleLog n k (a - j) - saddleLog n k (a - (j + 1))) / k -
        DiscreteGaussian.cutoffCost j (alphaReal n - a)) atTop (𝓝 0) :=
  cutoff_difference_at_fractional_phase hj _ (posK (by omega)) (centered (by omega))

private noncomputable abbrev L (j n k : ℕ) := saddleLog n k (tN j n)
private theorem ends {j : ℕ} (hj : j ≤ 2) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    0 ≤ L j n (K j n) ∧ L j n (K j n) ≤ C * X n ^ 2 := by
  obtain ⟨C, hC, hstep⟩ := one_color_shift_natural_log hj
  obtain ⟨_, _, hscale⟩ := alpha_scale_control
  refine ⟨d + C + 3, by positivity [dp], ?_⟩
  have hnle := (Metric.tendsto_nhds.mp (poly_small 1) (1 / 8) (by norm_num))
  filter_upwards [hstep, normal_mean hj, hscale, hnle, eventually_ge_atTop 2,
    alphaFloor_tendsto.eventually_ge_atTop 10] with n hs hnorm hα hnX hn ha
  let k := K j n
  let t := tN j n
  have ht : 0 < t := by dsimp [t, tN, aN]; omega
  obtain ⟨hkn, he, _, hl⟩ := threshold_first_crossing n ht
  have hk2 : 2 ≤ k := hnorm.1
  have hk : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ha' : (10 : ℝ) ≤ aN n := by exact_mod_cast ha
  have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
  have feasible (p : ℕ) (hp : 0 < p) (hT : T n p ∈ Icc (5 / 2 : ℝ) 5) : p < n ∧ n ≤ p * t := by
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
    have hlo : 1 < r n p := by dsimp [T] at hT; linarith [hT.2]
    have hhi : r n p ≤ (aN n : ℝ) - j := by dsimp [T] at hT; linarith [hT.1]
    have hh := (div_le_iff₀ hp').mp hhi
    rw [← Nat.cast_sub (by dsimp [aN]; omega : j ≤ aN n), mul_comm] at hh
    exact ⟨by exact_mod_cast (one_lt_div hp').mp hlo, by exact_mod_cast hh⟩
  have hkfe := feasible k (by omega) hnorm.2.2
  have hpfe := feasible (k - 1) (by omega) hnorm.2.1
  have hprev := hl (k - 1) (by change k - 1 < k; omega)
  have hy : Y n ≤ X n := by linarith [log_le_sub_one_of_pos (show 0 < X n by linarith [hα.2.1])]
  have hx : 1 ≤ X n := hα.2.1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.dist_eq, sub_zero, abs_lt, pow_one] at hnX
  have hX := (div_lt_iff₀ hn').mp hnX.2
  have hcap : t ≤ n := by
    apply (Nat.sub_le _ _).trans
    exact_mod_cast (show (aN n : ℝ) ≤ n by
      have hd : d ≤ 4 := (div_le_iff₀ (log_pos (by norm_num))).mpr (by linarith [log_two_gt_d9])
      have hh := hα.2.2.2.2; change (aN n : ℝ) ≤ 2 * d * X n at hh
      nlinarith only [hh, mul_le_mul_of_nonneg_right hd (log_natCast_nonneg n), hX])
  have h3 : (k - 1) * t + 1 ≤ n ^ 3 := by
    have hmul := Nat.mul_le_mul hpfe.1.le hcap
    nlinarith [Nat.mul_le_mul_right (n * n) hn]
  have hlog : log (((k - 1) * t + 1 : ℕ) : ℝ) ≤ 3 * X n := by
    simpa only [log_pow, Nat.cast_ofNat, X] using log_le_log (by positivity :
      0 < (((k - 1) * t + 1 : ℕ) : ℝ)) (show (((k - 1) * t + 1 : ℕ) : ℝ) ≤ (n : ℝ)^3 by
        exact_mod_cast h3)
  have hE := (log_expected_le_saddleLog_le hpfe.1 hpfe.2).2
  have hzero := log_nonpos (expected_nonnegative n (k - 1) t) hprev.le
  have hnext : k - 1 + 1 = k := by omega
  have hinc := hs (k - 1) (by omega) hnorm.2.1 (by simpa only [hnext] using hnorm.2.2)
  rw [hnext, abs_le] at hinc
  have hL := (log_nonneg he).trans (log_expected_le_saddleLog_le hkfe.1 hkfe.2).1
  refine ⟨hL, ?_⟩
  change _ ≤ L j n k - L j n (k - 1) - d * X n ^ 2 ∧
    L j n k - L j n (k - 1) - d * X n ^ 2 ≤ C * X n * Y n at hinc
  change L j n (k - 1) ≤ log (expected n (k - 1) t) + _ at hE
  change L j n k ≤ _
  nlinarith only [hinc.2, hE, hzero, hlog, mul_le_mul_of_nonneg_left hy
    (show 0 ≤ C * X n by positivity), mul_le_mul_of_nonneg_right hx (log_natCast_nonneg n)]

private theorem end_small {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) :
    Tendsto (fun n => L i n (K i n) / (K j n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := ends hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => C * (X n ^ 2 / (K j n : ℝ))) atTop (𝓝 0) by
      simpa using (logpow_over_K hj 2).const_mul C)
  · filter_upwards [h] with n hn; exact div_nonneg hn.1 (Nat.cast_nonneg _)
  · filter_upwards [h] with n hn
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg _)

private theorem telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) (s e : ℝ)
    (h : ∀ i, a ≤ i → i < b → |f (i + 1) - f i - s| ≤ e) :
    |f b - f a - ((b : ℝ) - a) * s| ≤ ((b : ℝ) - a) * e := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hl := abs_le.mp (ih (fun i hi hb => h i hi (by omega)))
    have hr := abs_le.mp (h b hab (by omega))
    rw [abs_le, Nat.cast_add_one]; constructor <;> linarith

private noncomputable abbrev delta (j n : ℕ) := (K (j + 1) n : ℝ) - K j n
private noncomputable abbrev diffL (j n : ℕ) := L (j + 1) n (K (j + 1) n) - L (j + 1) n (K j n)
private noncomputable abbrev cost (j n : ℕ) := DiscreteGaussian.cutoffCost j (alphaReal n - aN n)
private noncomputable def slope (j n : ℕ) :=
  if K j n < K (j + 1) n then diffL j n / (delta j n * X n ^ 2) else d

private theorem slope_lim {j : ℕ} (hj : j ≤ 1) : Tendsto (slope j) atTop (𝓝 d) := by
  obtain ⟨C, hC, hs⟩ := one_color_shift_natural_log (show j + 1 ≤ 2 by omega)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := Metric.tendsto_nhds.mp
    (show Tendsto (fun n => C * (Y n / X n)) atTop (𝓝 0) by simpa using Ysmall.const_mul C) ε hε
  filter_upwards [hsmall, hs, normal_mean (show j ≤ 2 by omega),
    normal_mean (show j + 1 ≤ 2 by omega), Xtop.eventually_gt_atTop 0] with n hεn hstep hA hB hx
  rw [Real.dist_eq] at hεn ⊢
  by_cases h : K j n < K (j + 1) n
  · have hd : 0 < delta j n := sub_pos.mpr (by exact_mod_cast h)
    have hm (p : ℕ) (hp : K j n ≤ p) (hp' : p ≤ K (j + 1) n) : T n p ∈ Icc (5 / 2 : ℝ) 5 := by
      have hA' : (0 : ℝ) < K j n := by exact_mod_cast (by omega : 0 < K j n)
      have hp0 : (0 : ℝ) < p := hA'.trans_le (by exact_mod_cast hp)
      have h₁ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n) hA'
        (show (K j n : ℝ) ≤ p by exact_mod_cast hp)
      have h₂ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n) hp0
        (show (p : ℝ) ≤ K (j + 1) n by exact_mod_cast hp')
      exact ⟨hA.2.2.1.trans (sub_le_sub_left h₁ _), (sub_le_sub_left h₂ _).trans hB.2.2.2⟩
    have htel := telescope (L (j + 1) n) h.le (d * X n ^ 2) (C * X n * Y n)
      (fun i hi hi' => hstep i (by omega) (hm i hi hi'.le) (hm (i + 1) (by omega) hi'))
    change |diffL j n - delta j n * (d * X n ^ 2)| ≤ delta j n * (C * X n * Y n) at htel
    rw [slope, ite_eq_left h]
    have hden : 0 < delta j n * X n ^ 2 := mul_pos hd (sq_pos_of_pos hx)
    rw [div_sub' hden.ne', abs_div, abs_of_pos hden]
    apply lt_of_le_of_lt ?_ ((le_abs_self (C * (Y n / X n))).trans_lt
      (by simpa only [sub_zero] using hεn))
    apply (div_le_iff₀ hden).mpr
    rw [show delta j n * X n ^ 2 * d = delta j n * (d * X n ^ 2) by ring]
    exact htel.trans_eq (by field_simp)
  · simpa only [slope, ite_eq_right h, sub_self, abs_zero] using hε

private theorem cost_bdd {j : ℕ} (hj : j ≤ 1) : ∀ᶠ n in atTop, |cost j n| ≤ 1 := by
  obtain ⟨_, _, _, _, hpos, hmax, bounds⟩ := DiscreteGaussian.cutoffCost_extrema hj
  filter_upwards [alphaFloor_tendsto.eventually_ge_atTop 1] with n hn
  have hα : 0 ≤ alphaReal n := by
    by_contra! h
    have he := Nat.floor_eq_zero.mpr (show alphaReal n < 1 by linarith); omega
  have hx : alphaReal n - (aN n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hα), by
      dsimp only [aN]; linarith [Nat.lt_floor_add_one (alphaReal n)]⟩
  have h := bounds _ hx
  rw [abs_of_pos (hpos.trans_le h.1)]; linarith [h.2, log_two_lt_d9]

/-- **Spacing of the actual successive bounded-coloring thresholds.** Fix $j=0$ or $1$ and write
$a=\lfloor\alpha_0(n)\rfloor$ and $x=\alpha_0(n)-a$. Let $K_j$ be the least number of colors
whose unordered first moment with size cutoff $a-j$ is at least one. Along every $n\to\infty$,
$(K_{j+1}-K_j)(\log n)^3/n-((\log2)^2/4)C_j(x)$ tends to zero, with natural logarithms.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024],
for the bounded first-moment crossing.
The quantitative crossing comparisons for the cutoffs used here are derived in this proof. -/
public theorem threshold_spacing {j : ℕ} (hj : j ≤ 1) :
    Tendsto (fun n : ℕ => let a := ⌊alphaReal n⌋₊
      ((threshold n (a - (j + 1)) : ℝ) - threshold n (a - j)) * (log n)^3 / n -
        (log 2)^2 / 4 * DiscreteGaussian.cutoffCost j (alphaReal n - a)) atTop (𝓝 0) := by
  let U (n : ℕ) := (K j n : ℝ) * X n / n / slope j n
  have hU : Tendsto U atTop (𝓝 (d⁻¹ / d)) := (normK (show j ≤ 2 by omega)).div (slope_lim hj) dp.ne'
  have h1 := (end_small (show j + 1 ≤ 2 by omega) (show j ≤ 2 by omega)).sub
    (end_small (show j ≤ 2 by omega) (show j ≤ 2 by omega))
  have h2 := h1.add (threshold_cutoff_cost hj)
  have h3 : Tendsto (fun n => diffL j n / (K j n : ℝ) - cost j n) atTop (𝓝 0) := by
    convert! h2 using 1
    · ext n
      change _ = (_ / _ - _ / _) + ((_ - _) / _ - _)
      dsimp only [diffL, L, K, cost, tN, aN]; ring
    · ring
  have h4 := hU.sub (tendsto_const_nhds (x := d⁻¹ / d))
  rw [sub_self] at h4
  have hv : Tendsto (fun n => cost j n * (U n - d⁻¹ / d)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero] at h4 ⊢
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [cost_bdd hj] with n hn
    change |cost j n * _| ≤ _
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hn
  have hsum := (h3.mul hU).add hv
  rw [zero_mul, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [order_K hj, posK (show j ≤ 2 by omega), Xtop.eventually_gt_atTop 0,
    eventually_ge_atTop 1, (slope_lim hj).eventually_const_le (half_lt_self dp)]
    with n hord hk hx hn hs
  have hs' : slope j n ≠ 0 := (lt_of_lt_of_le (half_pos dp) hs).ne'
  have hco : d⁻¹ / d = (log 2)^2 / 4 := by unfold d; field_simp; ring
  have hmain : diffL j n / (K j n : ℝ) * U n = delta j n * X n ^ 3 / n := by
    dsimp only [U]
    by_cases h : K j n < K (j + 1) n
    · have hdel : 0 < delta j n := sub_pos.mpr (by exact_mod_cast h)
      have he : slope j n * (delta j n * X n ^ 2) = diffL j n := by
        rw [slope, ite_eq_left h, div_mul_cancel₀ _ (by positivity : delta j n * X n ^ 2 ≠ 0)]
      rw [← he]; field_simp [hs']
    · have he := le_antisymm hord (le_of_not_gt h)
      simp only [diffL, delta, he, sub_self, zero_div, zero_mul]
  change (_ - cost j n) * U n + cost j n * (U n - d⁻¹ / d) = _
  rw [sub_mul, hmain, hco]
  change _ = delta j n * X n ^ 3 / n - _ * cost j n
  ring

private theorem shifted_window {j : ℕ} (hj : j ≤ 2) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ K j n →
      ((K j n : ℝ) - k) * X n ^ 2 ≤ γ * K j n →
      0 < k ∧ T n k ∈ Icc (5 / 2 : ℝ) 5 := by
  obtain ⟨_, _, hs⟩ := alpha_scale_control
  have hc := Metric.tendsto_nhds.mp (centered hj) (1 / 32) (by norm_num)
  filter_upwards [hs, hc, posK hj, normal_mean hj, alphaFloor_tendsto.eventually_ge_atTop 10,
    Xtop.eventually_ge_atTop (512 * (γ + 1))] with n hscale hcenter hK hn ha hx
  intro k hle hshift
  let A := (K j n : ℝ)
  let p := (k : ℝ)
  let x := X n
  have hA : 0 < A := Nat.cast_pos.mpr hK
  change 512 * (γ + 1) ≤ x at hx
  have hx1 : 1 ≤ x := hscale.2.1
  have hd : d ≤ 4 := (div_le_iff₀ (log_pos (by norm_num))).mpr (by linarith [log_two_gt_d9])
  have hd' : 8 / 3 ≤ d := (le_div_iff₀ (log_pos (by norm_num))).mpr (by linarith [log_two_lt_d9])
  change (A - p) * x ^ 2 ≤ γ * A at hshift
  have hpa : p ≤ A := Nat.cast_le.mpr hle
  have hxp : 0 < x := by linarith
  have hsub : (A - p) * x ≤ A / 512 := by
    apply le_of_mul_le_mul_right _ hxp
    nlinarith only [hshift, mul_le_mul_of_nonneg_right hx hA.le, hA]
  have hkp : A / 2 ≤ p := by
    nlinarith only [mul_le_mul_of_nonneg_left hx1 (sub_nonneg.mpr hpa), hsub, hA]
  have hp : 0 < p := by linarith
  have hrho : r n (K j n) ≤ 8 * x := by
    have h := hscale.2.2.2.2
    change (aN n : ℝ) ≤ 2 * d * x at h
    have hnon := hn.2.2.1
    change 5 / 2 ≤ (aN n : ℝ) - r n (K j n) at hnon
    nlinarith only [hnon, h, mul_le_mul_of_nonneg_right hd hxp.le]
  have hmesh : r n k - r n (K j n) ≤ 1 / 32 := by
    have h : (r n k - r n (K j n)) * p = r n (K j n) * (A - p) := by
      dsimp only [r, p, A] at *
      field_simp
    have h2 := mul_le_mul_of_nonneg_right hrho (sub_nonneg.mpr hpa)
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [h, h2, hsub, hkp]
  have hα : 0 ≤ alphaReal n := by
    by_contra! h
    have he := Nat.floor_eq_zero.mpr (show alphaReal n < 1 by linarith); omega
  have hfu := Nat.lt_floor_add_one (alphaReal n)
  change alphaReal n < (aN n : ℝ) + 1 at hfu
  rw [Real.dist_eq, sub_zero, abs_lt] at hcenter
  have hl : 8 / 3 - 1 / 32 ≤ T n (K j n) := by
    dsimp only [T, meanCenter] at hcenter ⊢
    linarith only [hd', hfu, hcenter.1]
  have hmono : r n (K j n) ≤ r n k := div_le_div_of_nonneg_left (Nat.cast_nonneg n) hp hpa
  refine ⟨Nat.cast_pos.mp hp, ⟨?_, (sub_le_sub_left hmono _).trans hn.2.2.2⟩⟩
  dsimp only [T] at hl ⊢; linarith only [hmesh, hl]

/-- **First-moment margin below the less restrictive crossing.** For each $j\in\{0,1\}$ there
exist constants $\beta,\eta>0$ such that for all large $n$ there is an integer $1\le k\le n$
with $k\le K_j-\beta n/(\log n)^3$. For $a=\lfloor\alpha_0(n)\rfloor$, its mean deficit
$a-n/k$ is in $[5/2,5]$ and $\log E_{n,k,a-j-1}+k\log2\ge\eta k$. The expected count here is
for ordinary bounded colorings; applying an orientation factor to a particular profile also
requires checking that the profile has no singleton classes.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024],
for the bounded first-moment crossing.
The quantitative crossing comparisons for the cutoffs used here are derived in this proof. -/
public theorem below_crossing_margin {j : ℕ} (hj : j ≤ 1) : ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 0 < k ∧ k ≤ n ∧
      let a := ⌊alphaReal n⌋₊
      β * n / (log n) ^ 3 ≤ (threshold n (a - j) : ℝ) - k ∧
        (a - n / (k : ℝ) : ℝ) ∈ Icc (5 / 2 : ℝ) 5 ∧
        η * k ≤ log (expected n k (a - (j + 1))) + k * log 2 := by
  obtain ⟨_, _, b, hbmem, hmin, hb, bounds⟩ := DiscreteGaussian.cutoffCost_extrema hj
  let M := DiscreteGaussian.cutoffCost j b
  have hM : 0 < M := hmin.trans_le (bounds b hbmem).1
  let e := (log 2 - M) / 16
  have he : 0 < e := by dsimp [e, M]; linarith
  let γ := e / (d + 1)
  have hγ : 0 < γ := div_pos he (by linarith [dp])
  have hγe : γ * (d + 1) = e := div_mul_cancel₀ _ (by linarith [dp])
  have hγε : γ ≤ e := (div_le_iff₀ (by linarith [dp])).mpr (by nlinarith [mul_pos he dp])
  obtain ⟨C, hC, hs⟩ := one_color_shift_natural_log (show j + 1 ≤ 2 by omega)
  obtain ⟨_, _, hscale⟩ := alpha_scale_control
  obtain ⟨_, _, hends⟩ := ends (show j ≤ 2 by omega)
  let β := γ * d⁻¹ / 4
  refine ⟨β, e, by dsimp [β]; positivity [dp], he, ?_⟩
  have hδ := (logpow_over_K (show j ≤ 2 by omega) 2).eventually_lt_const (half_pos hγ)
  have hlog := (logpow_over_K (show j ≤ 2 by omega) 1).eventually_lt_const
    (show 0 < e / 3 by positivity)
  have hratio := (normK (show j ≤ 2 by omega)).eventually_const_le (half_lt_self (inv_pos.mpr dp))
  have hgap := Metric.tendsto_nhds.mp (threshold_cutoff_cost hj) e he
  have hCsmall := Ysmall.eventually_lt_const (one_div_pos.mpr hC)
  filter_upwards [hδ, hlog, hratio, hgap, hs, hCsmall, shifted_window (show j ≤ 2 by omega) hγ,
    posK (show j ≤ 2 by omega), hends, hscale, Xtop.eventually_ge_atTop (γ + 2),
    alphaFloor_tendsto.eventually_ge_atTop 10, eventually_ge_atTop 2] with
    n hδ hlog hratio hgap hstep hCsmall hwin hk0 hends ha hx hten hn
  let A := K j n
  let x := X n
  let m := ⌊γ * A / x ^ 2⌋₊
  let k := A - m
  have hA : 0 < (A : ℝ) := Nat.cast_pos.mpr hk0
  have hx' : 0 < x := by change γ + 2 ≤ x at hx; linarith
  have hx1 : 1 ≤ x := ha.2.1
  have hm := Nat.floor_le (show 0 ≤ γ * A / x ^ 2 by positivity)
  have hm' := Nat.lt_floor_add_one (γ * A / x ^ 2)
  change (m : ℝ) ≤ _ at hm
  change _ < (m : ℝ) + 1 at hm'
  have hmx := (le_div_iff₀ (sq_pos_of_pos hx')).mp hm
  have hγx : γ < x^2 := by change γ + 2 ≤ x at hx; nlinarith [mul_le_mul_of_nonneg_right hx1 hx'.le]
  have hmA : m < A := Nat.cast_lt.mp (show (m : ℝ) < (A : ℝ) from
    hm.trans_lt ((div_lt_iff₀ (sq_pos_of_pos hx')).mpr
      (by nlinarith only [mul_lt_mul_of_pos_right hγx hA])))
  have hkA : k ≤ A := Nat.sub_le ..
  have hkpos : 0 < k := Nat.sub_pos_of_lt hmA
  have heq : (A : ℝ) - k = m := by rw [show (k : ℝ) = A - (m : ℝ) from Nat.cast_sub hmA.le]; ring
  have hT := (hwin k hkA (by rw [show (K j n : ℝ) - k = m from heq]; exact hmx)).2
  have hpCap : 0 < tN j n := Nat.sub_pos_of_lt (by dsimp [aN]; omega)
  have hAn := (threshold_first_crossing n hpCap).1
  have hkn : k ≤ n := hkA.trans hAn
  refine ⟨k, hkpos, hkn, ?_, hT, ?_⟩
  · change β * n / x ^ 3 ≤ (A : ℝ) - k
    rw [heq, div_le_iff₀ (pow_pos hx' 3)]
    change x ^ 2 / (A : ℝ) < γ / 2 at hδ
    change d⁻¹ / 2 ≤ (A : ℝ) * x / n at hratio
    have h1 := (div_lt_iff₀ hA).mp hδ
    have h2 := (div_lt_iff₀ (sq_pos_of_pos hx')).mp hm'
    have h3 := (le_div_iff₀ (by exact_mod_cast (by omega : 0 < n))).mp hratio
    have hh : γ / 2 * A ≤ m * x ^ 2 := by nlinarith only [h1, h2]
    dsimp only [β]
    nlinarith only [mul_le_mul_of_nonneg_right hh hx'.le, mul_le_mul_of_nonneg_left h3 hγ.le]
  · have hxphase : alphaReal n - (aN n : ℝ) ∈ Icc (0 : ℝ) 1 := by
      have hα : 0 ≤ alphaReal n := by
        by_contra! h; have he' := Nat.floor_eq_zero.mpr (show alphaReal n < 1 by linarith); omega
      exact ⟨sub_nonneg.mpr (Nat.floor_le hα), by
        dsimp [aN]; linarith [Nat.lt_floor_add_one (alphaReal n)]⟩
    have hcm : cost j n ≤ M := (bounds _ hxphase).2
    rw [Real.dist_eq, sub_zero, abs_lt] at hgap
    change _ < (L j n A - L (j + 1) n A) / (A : ℝ) - cost j n ∧
      (L j n A - L (j + 1) n A) / (A : ℝ) - cost j n < e at hgap
    have hdiff : (L j n A - L (j + 1) n A) / (A : ℝ) ≤ M + e := by linarith only [hgap.2, hcm]
    have hLA := (div_le_iff₀ hA).mp hdiff
    have hwindow (i : ℕ) (hi : k ≤ i) (hi' : i ≤ A) : T n i ∈ Icc (5 / 2 : ℝ) 5 := by
      apply (hwin i hi' _).2
      have hh : (A : ℝ) - i ≤ m := by rw [← heq]; exact sub_le_sub_left (Nat.cast_le.mpr hi) _
      exact (mul_le_mul_of_nonneg_right hh (sq_nonneg x)).trans hmx
    have htel := telescope (L (j + 1) n) hkA (d * x ^ 2) (C * x * Y n)
      (fun i hi hi' => hstep i (by omega) (hwindow _ hi hi'.le) (hwindow _ (by omega) hi'))
    rw [heq, abs_le] at htel
    have hslow : C * Y n ≤ x := by
      have hh := (div_lt_iff₀ hx').mp hCsmall
      have hmul := mul_le_mul_of_nonneg_left hh.le hC.le
      simpa [mul_assoc, hC.ne'] using hmul
    have hincr : L (j + 1) n A - L (j + 1) n k ≤ e * A := by
      calc
        _ ≤ m * (d * x ^ 2) + m * (C * x * Y n) := by linarith only [htel.2]
        _ ≤ (m * x ^ 2) * (d + 1) := by
          nlinarith only [mul_le_mul_of_nonneg_left hslow
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hx'.le)]
        _ ≤ (γ * A) * (d + 1) := mul_le_mul_of_nonneg_right hmx (by linarith [dp])
        _ = _ := by rw [← hγe]; ring
    have hia : (10 : ℝ) ≤ aN n := by exact_mod_cast (by assumption : 10 ≤ ⌊alphaReal n⌋₊)
    have hkr : 0 < (k : ℝ) := by exact_mod_cast hkpos
    have hkn' : k < n := by
      have h1 : 1 < r n k := by dsimp only [T] at hT; linarith [hT.2]
      exact_mod_cast (one_lt_div hkr).mp h1
    have hja : j + 1 ≤ aN n := by dsimp [aN]; omega
    have hfit : n ≤ k * tN (j + 1) n := by
      have hhi : r n k ≤ aN n - ((j + 1 : ℕ) : ℝ) := by
        dsimp only [T] at hT; push_cast; linarith [hT.1, show (j : ℝ) ≤ 1 by exact_mod_cast hj]
      have hh := (div_le_iff₀ hkr).mp hhi
      rw [← Nat.cast_sub hja, mul_comm] at hh
      exact_mod_cast hh
    have htail := (log_expected_le_saddleLog_le hkn' hfit).2
    have hlog' : log (((k * tN (j + 1) n + 1 : ℕ) : ℝ)) ≤ 3 * x := by
      have ht_small : tN (j + 1) n ≤ n := by
        have hh : (aN n : ℝ) ≤ 8 * x := by
          have hd : d ≤ 4 := (div_le_iff₀ (log_pos (by norm_num))).mpr (by linarith [log_two_gt_d9])
          nlinarith only [ha.2.2.2.2, mul_le_mul_of_nonneg_right hd hx'.le]
        have hlogA : x / (A : ℝ) < e / 3 := by simpa only [pow_one] using hlog
        have he1 : e ≤ 1 / 16 := by dsimp only [e]; linarith [log_two_lt_d9]
        have hlow := (div_lt_iff₀ hA).mp hlogA
        have hcap : aN n ≤ A := by exact_mod_cast (show (aN n : ℝ) ≤ A by
          nlinarith only [hh, hlow, mul_le_mul_of_nonneg_right he1 hA.le, hA])
        exact (Nat.sub_le _ _).trans (hcap.trans hAn)
      have h3 : k * tN (j + 1) n + 1 ≤ n ^ 3 := by
        have hmul := Nat.mul_le_mul hkn ht_small
        nlinarith [Nat.mul_le_mul_right (n * n) hn]
      simpa only [log_pow, Nat.cast_ofNat, X] using log_le_log (by positivity :
        0 < ((k * tN (j + 1) n + 1 : ℕ) : ℝ))
        (show ((k * tN (j + 1) n + 1 : ℕ) : ℝ) ≤ (n : ℝ)^3 by exact_mod_cast h3)
    have hlogA : x / (A : ℝ) < e / 3 := by simpa only [pow_one] using hlog
    have hlerr := (div_lt_iff₀ hA).mp hlogA
    have hmle : (m : ℝ) ≤ e * A := by
      have h1 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
      nlinarith only [hmx, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m),
        mul_le_mul_of_nonneg_right hγε hA.le]
    have hmul := mul_le_mul_of_nonneg_left (show (A : ℝ) - k ≤ e * A by linarith)
      (log_pos (by norm_num : (1 : ℝ) < 2)).le
    change e * k ≤ log (expected n k (tN (j + 1) n)) + _
    have herr : log 2 - M = 16 * e := by dsimp [e]; ring
    have hkerr := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkA) he.le
    have hlogerr := mul_le_mul_of_nonneg_right log_two_lt_d9.le (mul_nonneg he.le hA.le)
    nlinarith only [hends.1, hLA, hincr, htail, hlog', hlerr, hmul, hkerr, hlogerr,
      mul_nonneg he.le hA.le, congrArg (· * (A : ℝ)) herr]

end SimpleGraph.BoundedColoring
