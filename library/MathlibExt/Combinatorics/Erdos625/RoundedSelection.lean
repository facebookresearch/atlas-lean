/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.GibbsRatios
public import MathlibExt.Combinatorics.Erdos625.CommonRates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Filter Real Topology DiscreteGaussian

private noncomputable abbrev A (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev H := negMulLog
private noncomputable abbrev γ : ℝ := 347 / 1000
private noncomputable abbrev c : ℝ := log 2 / 2

private theorem clip {a j : ℕ} {u T : ℝ} (ha : 10000 ≤ a) (hj : j ≤ 2)
    (hs : ∑ i ∈ Ico j a, finiteProbability a j u i = 1)
    (hm : ∑ i ∈ Ico j a, (i : ℝ) * finiteProbability a j u i = T)
    (hT : 0 ≤ T) (hT' : T ≤ j + 71 / 25) (y r : ℕ → ℝ)
    (hr : ∀ i ∈ Ico j a, 0 ≤ r i ∧ r i ≤ y i) :
    let I := Ico j a
    let E := ∑ i ∈ I, |y i - finiteProbability a j u i|
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (∑ i ∈ I, r i) - x ∧ (∑ i ∈ I, r i) - x ≤ E ∧
      γ * ∑ i ∈ I, ((i : ℝ) - T) * r i ≤ H x + γ * a * E := by
  intro I E
  let p := finiteProbability a j u
  let f (i : ℕ) := min (r i) (p i)
  have hp (i) (hi : i ∈ I) : 0 ≤ p i := by
    obtain ⟨_, _, h⟩ := finiteProbability_log_lower j (show 0 < |u|+1 by positivity)
    exact (h a i u ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩ hi).1.le
  have hf (i) (hi : i ∈ I) : 0 ≤ f i ∧ f i ≤ p i :=
    ⟨le_min (hr i hi).1 (hp i hi), min_le_right ..⟩
  let x := ∑ i ∈ I, f i
  have hd (i) (hi : i ∈ I) : r i - f i ≤ |y i-p i| := by
    dsimp only [f]; rcases le_total (r i) (p i) with h | h
    · rw [min_eq_left h, sub_self]; exact abs_nonneg _
    · rw [min_eq_right h]; linarith only [(hr i hi).2, le_abs_self (y i-p i)]
  have he := sum_le_sum (fun i hi => hd i hi)
  rw [sum_sub_distrib] at he
  refine ⟨x, ⟨sum_nonneg fun i hi => (hf i hi).1, (sum_le_sum fun i hi => (hf i hi).2).trans_eq hs⟩,
    sub_nonneg.mpr (sum_le_sum fun i _ => min_le_left ..), he, ?_⟩
  have bound (i) (hi : i ∈ I) : ((i : ℝ)-T)*r i - ((i : ℝ)-T)*f i ≤ a * |y i-p i| := by
    rw [← mul_sub]
    apply mul_le_mul (by linarith only [hT, Nat.cast_le (α := ℝ) |>.mpr (mem_Ico.mp hi).2.le])
      (hd i hi) (sub_nonneg.mpr (min_le_left ..)) (Nat.cast_nonneg _)
  have hb := sum_le_sum bound
  rw [sum_sub_distrib, ← mul_sum] at hb
  have hc := finiteProbability_selection ha hj u T hs hm hT' f hf
  change γ * _ ≤ H x at hc
  linarith only [hc, mul_le_mul_of_nonneg_left hb (by norm_num [γ] : 0 ≤ γ)]

/-- **Entropy slack under rounding and a change of mass.** Fix $\epsilon>0$. There is
$\theta>0$ such that for every corrected Gibbs law on $j\le i<a$ with $a\ge10000$, $j\le2$,
mean $0\le T\le j+71/25$, and every rounded law $y$ with $a\sum|y_i-p_i|\le\theta$,
any selection $0\le r_i\le y_i$ whose mass is within $\theta$ of $z\in[0,1]$ satisfies
$(\log 2/2)\sum(i-T)r_i\le(999/1000)(-z\log z)+\epsilon$. The tolerance is independent
of the number of bins and of the law.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, (2.1))][heckelPanagiotou2024],
for the distinction between class counts and vertex fractions.
The uniform error estimates for fractional selections of the rounded counts are derived here. -/
public theorem selection_rounding_slack {ε : ℝ} (he : 0 < ε) : ∃ θ : ℝ, 0 < θ ∧
    ∀ {a j : ℕ} {u T z : ℝ}, 10000 ≤ a → j ≤ 2 →
    (∑ i ∈ Ico j a, finiteProbability a j u i) = 1 →
    (∑ i ∈ Ico j a, (i : ℝ) * finiteProbability a j u i) = T → 0 ≤ T → T ≤ j + 71 / 25 →
    ∀ y r : ℕ → ℝ, (∀ i ∈ Ico j a, 0 ≤ r i ∧ r i ≤ y i) → z ∈ Set.Icc (0 : ℝ) 1 →
    a * (∑ i ∈ Ico j a, |y i - finiteProbability a j u i|) ≤ θ →
    |(∑ i ∈ Ico j a, r i) - z| ≤ θ → log 2 / 2 * (∑ i ∈ Ico j a, ((i : ℝ) - T) * r i) ≤
      (999 / 1000) * negMulLog z + ε := by
  obtain ⟨η, hη, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous continuous_negMulLog.continuousOn :
      UniformContinuousOn H (Set.Icc (0 : ℝ) 1)) (ε/2) (half_pos he)
  let θ := min (η/3) (ε/2)
  refine ⟨θ, lt_min (by positivity) (half_pos he), ?_⟩
  intro a j u T z ha hj hs hm hT ht y r hr hz hE hclose
  obtain ⟨x, hx, hpos, hclip, hb⟩ := clip ha hj hs hm hT ht y r hr
  let E := ∑ i ∈ Ico j a, |y i - finiteProbability a j u i|
  have hE0 : 0 ≤ E := sum_nonneg fun _ _ => abs_nonneg _
  have hE1 : E ≤ θ := (le_mul_of_one_le_left hE0 (by exact_mod_cast (by omega : 1 ≤ a))).trans hE
  have hdist : dist x z < η := by
    rw [Real.dist_eq, abs_lt]; constructor <;>
      linarith only [(abs_le.mp hclose).1, (abs_le.mp hclose).2, hpos, hclip, hE1,
        (min_le_left (η/3) (ε/2)), hη]
  have hH := hcont x hx z hz hdist
  rw [Real.dist_eq, abs_lt] at hH
  let D := ∑ i ∈ Ico j a, ((i : ℝ)-T)*r i
  have hHz := negMulLog_nonneg hz.1 hz.2
  have hnum : c ≤ (999/1000)*γ := by dsimp [c,γ]; linarith [log_two_lt_d9]
  by_cases hD : 0 ≤ D
  · have he' : γ * a * E ≤ θ := by
      calc
        _ = γ * ((a : ℝ)*E) := mul_assoc ..
        _ ≤ γ * θ := mul_le_mul_of_nonneg_left hE (by norm_num [γ])
        _ ≤ θ := mul_le_of_le_one_left (le_min (by positivity) (half_pos he).le) (by norm_num [γ])
    change γ*D ≤ H x + γ*a*E at hb
    change c*D ≤ (999/1000)*H z + ε
    have hθ : θ ≤ ε/2 := min_le_right ..
    calc
      _ ≤ ((999/1000)*γ)*D := mul_le_mul_of_nonneg_right hnum hD
      _ = (999/1000)*(γ*D) := mul_assoc ..
      _ ≤ (999/1000)*(H z + ε) := mul_le_mul_of_nonneg_left
        (by linarith only [hb, hH.2, he', hθ]) (by norm_num)
      _ ≤ _ := by linarith only [he]
  · have h := mul_nonpos_of_nonneg_of_nonpos (half_pos (log_pos (by norm_num : (1:ℝ)<2))).le
      (le_of_not_ge hD)
    linarith only [h, hHz, he]

private theorem scale_errors {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ n : ℕ in atTop,
    10000 ≤ A n ∧ 5 ≤ θ * ((A n : ℝ) - 5) ∧
      2 * (A n : ℝ) * (A n + 1 : ℝ) * (A n : ℝ) ≤ θ * n := by
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound
      (show 0 < θ / 2048 by positivity))
  obtain ⟨_, _, hs⟩ := alpha_scale_control
  have hAt := (tendsto_natCast_atTop_atTop (R := ℝ)).comp alphaFloor_tendsto
  filter_upwards [hs, hg, hAt.eventually_ge_atTop (5 / θ + 5),
    alphaFloor_tendsto.eventually_ge_atTop 10000] with n h hg hlarge ha
  change 5 / θ + 5 ≤ (A n : ℝ) at hlarge
  have hx : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
  change ‖log (n : ℝ) ^ (3 : ℝ)‖ ≤ θ / 2048 * ‖(n : ℝ) ^ (1 : ℝ)‖ at hg
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_one, norm_eq_abs,
    abs_of_nonneg (pow_nonneg hx _), norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at hg
  change 10000 ≤ A n at ha
  have hA0 : (1 : ℝ) ≤ A n := by exact_mod_cast (show 1 ≤ A n by omega)
  have hA : (A n : ℝ) ≤ 8 * log n := by
    have hd : (2 : ℝ) / log 2 ≤ 4 := (div_le_iff₀ (log_pos (by norm_num))).mpr
      (by linarith [log_two_gt_d9])
    linarith only [h.2.2.2.2, mul_le_mul_of_nonneg_right hd hx]
  refine ⟨ha, ?_, ?_⟩
  · have hh : 5 / θ ≤ (A n : ℝ)-5 := by linarith
    linarith only [(div_le_iff₀ hθ).mp hh]
  · have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (A n)) hA 3
    nlinarith only [hpow, hg, mul_le_mul_of_nonneg_right hA0
      (sq_nonneg (A n : ℝ))]

private theorem bin_stats (a j : ℕ) (v : ℕ → ℕ) :
    (∑ i ∈ Ico j a, (v i : ℝ)) = (sizesFromDeficits a j v).card ∧
    (∑ i ∈ Ico j a, (i : ℝ) * v i) + (sizesFromDeficits a j v).sum =
      (a : ℝ) * (sizesFromDeficits a j v).card := by
  have hcard : (sizesFromDeficits a j v).card = ∑ i ∈ Ico j a, v i := by
    simp only [sizesFromDeficits, Multiset.card_sum, Multiset.card_replicate]
  have hsum : (sizesFromDeficits a j v).sum = ∑ i ∈ Ico j a, (a-i)*v i := by
    simp [sizesFromDeficits, Multiset.sum_sum, mul_comm]
  constructor
  · exact_mod_cast hcard.symm
  · exact_mod_cast (show (∑ i ∈ Ico j a, i*v i) + (sizesFromDeficits a j v).sum =
        a*(sizesFromDeficits a j v).card by
      rw [hsum, hcard, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun i hi => by rw [← add_mul, Nat.add_sub_of_le (mem_Ico.mp hi).2.le])

private theorem bin_bias {a j k : ℕ} (ρ : ℝ) (v : ℕ → ℕ) :
    (∑ i ∈ Ico j a, ((i : ℝ) - (a - ρ)) * (v i / (k : ℝ))) =
      (ρ * (sizesFromDeficits a j v).card - (sizesFromDeficits a j v).sum) / k := by
  obtain ⟨hc, h⟩ := bin_stats a j v
  simp only [← mul_div_assoc, ← sum_div, sub_mul, sum_sub_distrib, ← mul_sum, hc]
  congr 1; linarith only [h]

private theorem class_volume {a j k n : ℕ} {y v : ℕ → ℕ} (hk : 0 < k) (hn : 0 < n)
    (hc : (sizesFromDeficits a j y).card = k) (hs : (sizesFromDeficits a j y).sum = n)
    (hv : ∀ i ∈ Ico j a, v i ≤ y i) {θ : ℝ} (hθ : 0 < θ) (ht : (a : ℝ) - n / (k : ℝ) ≤ 5)
    (hscale : 5 ≤ θ * ((a : ℝ) - 5)) :
    let r := sizesFromDeficits a j v
    |r.card / (k : ℝ) - r.sum / (n : ℝ)| ≤ θ := by
  intro r
  let ρ := n / (k : ℝ)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : ρ * k = n := div_mul_cancel₀ _ hk'.ne'
  obtain ⟨hcy, hmy⟩ := bin_stats a j y
  obtain ⟨hcr, hmr⟩ := bin_stats a j v
  rw [hc, hs] at hmy
  rw [hc] at hcy
  have hc' : (r.card : ℝ) ≤ k := hcr ▸ ((sum_le_sum fun i hi => Nat.cast_le (α := ℝ) |>.mpr
    (hv i hi)).trans_eq hcy)
  have hle := sum_le_sum (s := Ico j a) (fun i hi => mul_le_mul_of_nonneg_left
    ((Nat.cast_le (α := ℝ)).mpr (hv i hi)) (Nat.cast_nonneg (α := ℝ) i))
  have hnon := sum_nonneg (s := Ico j a) (fun (i : ℕ) _ =>
    mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) (v i)))
  have hTa : 0 ≤ (a : ℝ)-ρ := by
    apply nonneg_of_mul_nonneg_left (b := (k : ℝ)) _ hk'
    rw [sub_mul, he]; linarith only [hmy, hle, hnon]
  have hmag : |ρ*r.card-r.sum| ≤ (a-ρ)*k := by
    rw [abs_le]; constructor <;> nlinarith only [hmy, hmr, hle, hnon, he,
      mul_le_mul_of_nonneg_left hc' hTa, mul_nonneg hTa (Nat.cast_nonneg (α := ℝ) r.card)]
  have herr : (a : ℝ)-ρ ≤ θ*ρ := ht.trans (hscale.trans
    (mul_le_mul_of_nonneg_left (by linarith only [ht] : (a : ℝ)-5 ≤ ρ) hθ.le))
  have hclose := hmag.trans (mul_le_mul_of_nonneg_right herr hk'.le)
  rw [mul_assoc, he] at hclose
  rw [show r.card / (k : ℝ) - r.sum / (n : ℝ) = (ρ*r.card-r.sum)/n by dsimp [ρ]; field_simp,
    abs_div, abs_of_pos hn', div_le_iff₀ hn']
  exact hclose

/-- **Uniform size bias for the integer profiles below the active crossing.** Fix $\epsilon>0$.
For all sufficiently large $n$, let $a=\lfloor\alpha_0(n)\rfloor$, $0\le j\le2$, with $a-j$
one less than the active chromatic cutoff. Suppose $y$ gives a complete $k$-class profile with
$k$ no larger than the active crossing, and its counts differ from $k$ times a corrected Gibbs
law of mean $a-n/k$ by at most $2(a+1)$ in total absolute error. For every residual submultiset
$r$, put $s=\sum r$, $z=s/n$, and $\rho=n/k$. Then
$(\log2/2)(\rho |r|-s)/k\le(999/1000)(-z\log z)+\epsilon$.
The error is uniform in $r$ and is measured at its vertex fraction, not its class fraction.
At $z=0$ the entropy term is zero.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The uniform error estimates for fractional selections of the rounded counts are derived here. -/
public theorem rounded_profile_bias {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    let a := ⌊alphaReal n⌋₊
    ∀ (j k : ℕ) (u : ℝ) (y : ℕ → ℕ), j ≤ 2 → a - j = phaseCap n - 1 → 0 < k →
    k ≤ threshold n (phaseCap n) → (sizesFromDeficits a j y).sum = n →
    (sizesFromDeficits a j y).card = k → (∑ i ∈ Ico j a, finiteProbability a j u i) = 1 →
    (∑ i ∈ Ico j a, (i : ℝ) * finiteProbability a j u i) = a - n / (k : ℝ) →
    (∑ i ∈ Ico j a, |(y i : ℝ) - k * finiteProbability a j u i|) ≤ 2 * (a + 1 : ℝ) →
    ∀ r ≤ sizesFromDeficits a j y, log 2 / 2 * (((n / (k : ℝ)) * r.card - r.sum) / k) ≤
      999 / 1000 * negMulLog (r.sum / (n : ℝ)) + ε := by
  obtain ⟨θ, hθ, hsel⟩ := selection_rounding_slack he
  filter_upwards [scale_errors hθ, below_crossing_mean_deficit (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop 1] with n hsc hb hn
  intro a j k u y hj ht hk hK hnfit hkfit hp hm hdist r hr
  change 10000 ≤ a ∧ _ at hsc
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let ρ := n / (k : ℝ)
  let T := (a : ℝ)-ρ
  let I := Ico j a
  have hT' := (hb k hk hK).2
  rw [← ht, Nat.cast_sub (by omega : j ≤ a)] at hT'
  have hmax : T ≤ j+71/25 := by dsimp [T,ρ]; linarith only [hT']
  have hT5 : T ≤ 5 := by linarith only [hmax, show (j : ℝ) ≤ 2 by exact_mod_cast hj]
  have hTa : 0 ≤ T := by
    dsimp only [T, ρ]; rw [← hm]; exact sum_nonneg fun i hi => mul_nonneg (by positivity)
      (by obtain ⟨_, _, h⟩ := finiteProbability_log_lower j (show 0 < |u|+1 by positivity)
          exact (h a i u ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩ hi).1.le)
  obtain ⟨v, hv, heq⟩ := sizesFromDeficits_subprofile hr
  let Y (i : ℕ) := (y i : ℝ) / k
  let R (i : ℕ) := (v i : ℝ) / k
  have hz : r.sum / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one hn').mpr ?_⟩
    obtain ⟨q, hq⟩ := exists_add_of_le hr
    rw [hq, Multiset.sum_add] at hnfit; exact_mod_cast (by omega : r.sum ≤ n)
  have hscale : (a : ℝ) * (2*(a+1)) ≤ θ*k := by
    have hnk : (n : ℝ) ≤ a*k := (div_le_iff₀ hk').mp (by linarith only [hTa] : ρ ≤ a)
    apply le_of_mul_le_mul_right _ (show 0 < (a : ℝ) by exact_mod_cast (by omega : 0 < a))
    nlinarith only [hsc.2.2, mul_le_mul_of_nonneg_left hnk hθ.le]
  have hE : (a : ℝ)*(∑ i ∈ I, |Y i - finiteProbability a j u i|) ≤ θ := by
    have heq' (i : ℕ) : |Y i - finiteProbability a j u i| =
        |(y i : ℝ) - k*finiteProbability a j u i| / k := by
      dsimp only [Y]
      rw [show (y i : ℝ)/k - finiteProbability a j u i =
        ((y i : ℝ)-k*finiteProbability a j u i)/k by field_simp, abs_div, abs_of_pos hk']
    simp_rw [heq']; rw [← sum_div, ← mul_div_assoc, div_le_iff₀ hk']
    exact (mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)).trans hscale
  have hclose := class_volume hk hn hkfit hnfit hv hθ hT5 hsc.2.1
  rw [heq] at hclose
  have hR : (∑ i ∈ I, R i) = r.card / (k : ℝ) := by
    dsimp only [R]; rw [← sum_div, (bin_stats a j v).1, heq]
  have h := hsel hsc.1 hj hp hm hTa hmax Y R (fun i hi => ⟨by dsimp [R]; positivity,
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hv i hi)) hk'.le⟩) hz hE (hR ▸ hclose)
  simpa only [R, T, bin_bias, heq] using h

end SimpleGraph.BoundedColoring
