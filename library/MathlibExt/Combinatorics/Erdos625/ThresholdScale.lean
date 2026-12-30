/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.Recenter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Real Filter Set Topology

private noncomputable abbrev d : ℝ := 2 / log 2
private noncomputable abbrev c : ℝ := log 2 / 2
private theorem dpos : 0 < d := div_pos (by norm_num) (log_pos (by norm_num))
private theorem cd : c * d = 1 := by unfold c d; field_simp

/-- **Real threshold for the independent-set size.** For $n>1$, this is
$\alpha_0(n)=2\log_2 n-2\log_2\log_2 n+2\log_2(e/2)+1$, written in natural logarithms as
$d(\log n-\log(d\log n)+1)+1$, with $d=2/\log 2$. At $n=0,1$ the latter formula is used with
$\log 0=0$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale.
The formula above defines the version used here. -/
@[expose] public noncomputable def alphaReal (n : ℕ) : ℝ :=
  (2 / log 2) * (log n - log ((2 / log 2) * log n) + 1) + 1

private noncomputable abbrev aFloor (n : ℕ) := ⌊alphaReal n⌋₊

private theorem logs_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem scale_control : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
    1 ≤ log (log n) ∧ 1 ≤ log n ∧ |(aFloor n : ℝ) - d * log n| ≤ B * log (log n) ∧
    (d / 2) * log n ≤ aFloor n ∧ (aFloor n : ℝ) ≤ 2 * d * log n := by
  let A := 1 + d * (1 - log d)
  let B := d + |A| + 1
  have hd := dpos
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  have hsmall := logs_top.eventually (Real.isLittleO_log_id_atTop.bound
    (show 0 < d / (2 * B) by positivity))
  filter_upwards [hsmall, logs_top.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp logs_top).eventually_ge_atTop 1] with n hn hx hy
  change 1 ≤ log (log n) at hy
  have hn' : 0 < log n := by linarith
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos hn', abs_of_nonneg (by linarith :
    0 ≤ log (log n))] at hn
  have hy' : B * log (log n) ≤ d / 2 * log n := by
    calc
      B * log (log n) ≤ B * (d / (2 * B) * log n) := mul_le_mul_of_nonneg_left hn hB.le
      _ = _ := by field_simp
  have hform : alphaReal n = d * log n - d * log (log n) + A := by
    unfold alphaReal A
    rw [log_mul dpos.ne' hn'.ne']
    ring
  have hb1 : |A| ≤ |A| * log (log n) := by nlinarith [mul_nonneg (abs_nonneg A) (sub_nonneg.mpr hy)]
  have hraw : d / 2 * log n + 1 ≤ alphaReal n := by
    rw [hform]; dsimp [B] at hy'; nlinarith only [hy', hb1, neg_abs_le A, hy]
  have hα : 0 ≤ alphaReal n := by nlinarith [mul_nonneg hd.le hn'.le]
  have hfl := Nat.floor_le hα
  have hfu := Nat.lt_floor_add_one (alphaReal n)
  change (aFloor n : ℝ) ≤ alphaReal n at hfl
  change alphaReal n < (aFloor n : ℝ) + 1 at hfu
  have hab : |(aFloor n : ℝ) - d * log n| ≤ B * log (log n) := by
    rw [abs_le]
    rw [hform] at hfl hfu
    dsimp only [B]
    constructor <;> nlinarith only [hfl, hfu, hb1, le_abs_self A, neg_abs_le A, hy,
      mul_nonneg hd.le (show 0 ≤ log (log n) by linarith)]
  exact ⟨hy, hx, hab, by linarith, by linarith [(abs_le.mp hab).2]⟩

/-- **Growth of the integer independence threshold.** The integer part of $\alpha_0(n)$ tends to
infinity as $n\to\infty$, where $\alpha_0(n)=2\log_2 n-2\log_2\log_2 n+2\log_2(e/2)+1$ for
$n>1$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale.
The elementary estimates here are for the stated independent-edge cutoffs. -/
public theorem alphaFloor_tendsto : Tendsto (fun n => ⌊alphaReal n⌋₊) atTop atTop := by
  obtain ⟨_, _, h⟩ := scale_control
  rw [tendsto_atTop]
  intro N
  have hlim := logs_top.eventually_ge_atTop ((N : ℝ) / (d / 2))
  filter_upwards [h, hlim] with n hn hN
  have hh := (div_le_iff₀ (half_pos dpos)).mp hN
  exact_mod_cast (show (N : ℝ) ≤ (aFloor n : ℝ) by linarith [hn.2.2.2.1])

/-- **One-color shift in natural logarithms.** Fix an integer $0\le j\le2$. There is a constant
$D>0$ such that for all sufficiently large $n$ the following holds uniformly in positive $k$.
Write $a=\lfloor\alpha_0(n)\rfloor$, and assume that $a-n/k$ and $a-n/(k+1)$ both belong to
$[5/2,5]$. Then the difference between $L(n,k+1,a-j)-L(n,k,a-j)$ and
$2(\log n)^2/\log 2$ has absolute value at most $D\log n\log\log n$, where all logarithms in
this estimate are natural and $L$ is the optimized bounded-coloring log first moment.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024],
for the bounded first-moment crossing.
The elementary estimates here are for the stated independent-edge cutoffs. -/
public theorem one_color_shift_natural_log {j : ℕ} (hj : j ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k →
      let a := ⌊alphaReal n⌋₊
      (a - n / (k : ℝ) : ℝ) ∈ Icc (5 / 2 : ℝ) 5 →
      (a - n / ((k + 1 : ℕ) : ℝ) : ℝ) ∈ Icc (5 / 2 : ℝ) 5 →
      |saddleLog n (k + 1) (a - j) - saddleLog n k (a - j) - 2 / log 2 * (log n) ^ 2| ≤
        D * log n * log (log n) := by
  obtain ⟨C, hC, hc⟩ := one_color_difference hj
  obtain ⟨B, hB, hb⟩ := scale_control
  have hd := dpos
  have hc0 : 0 < c := half_pos (log_pos (by norm_num))
  let M := C * (2 * d + 1) + 2
  refine ⟨M + 3 * c * d * B, by dsimp [M]; positivity, ?_⟩
  filter_upwards [alphaFloor_tendsto.eventually hc, hb, alphaFloor_tendsto.eventually_ge_atTop 6,
    eventually_ge_atTop 2] with n hstep hbnd ha6 hn2
  intro k hk a hT hT'
  obtain ⟨hy, hx, hα, _, hu⟩ := hbnd
  change (6 : ℕ) ≤ a at ha6
  change |(a : ℝ) - d * log n| ≤ _ at hα
  change (a : ℝ) ≤ 2 * d * log n at hu
  have hK : k ≤ n := by
    have h6 : (6 : ℝ) ≤ a := by exact_mod_cast ha6
    have hratio : 1 ≤ n / (k : ℝ) := by linarith [hT.2]
    exact_mod_cast (one_le_div (by exact_mod_cast hk)).mp hratio
  have hklog : log (k + 1 : ℕ) ≤ 2 * log n := by
    have h1 : k + 1 ≤ n ^ 2 := by nlinarith [Nat.zero_le ((n - 1) ^ 2)]
    have h := log_le_log (show (0 : ℝ) < (k + 1 : ℕ) by positivity)
      (show ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 by exact_mod_cast h1)
    simpa only [log_pow, Nat.cast_ofNat] using h
  have hs := hstep n k hk hT hT'
  let e := saddleLog n (k + 1) (a - j) - saddleLog n k (a - j)
  change |e + log (k + 1 : ℕ) - c * (a : ℝ) ^ 2| ≤ C * (a + 1) at hs
  have herr : |c * (a : ℝ) ^ 2 - d * (log n) ^ 2| ≤ 3 * c * d * B * log n * log (log n) := by
    have he : c * (a : ℝ) ^ 2 - d * (log n) ^ 2 =
        c * ((a : ℝ) - d * log n) * ((a : ℝ) + d * log n) := by
      linear_combination (d * (log n) ^ 2) * cd
    rw [he, abs_mul, abs_mul, abs_of_pos hc0,
      abs_of_nonneg (by positivity : 0 ≤ (a : ℝ) + d * log n)]
    calc
      _ ≤ c * (B * log (log n)) * (3 * d * log n) := by
        gcongr
        nlinarith only [hu]
      _ = _ := by ring
  have hbase : C * ((a : ℝ) + 1) + log (k + 1 : ℕ) ≤ M * log n := by
    dsimp only [M]
    nlinarith only [hklog, mul_le_mul_of_nonneg_left hu hC.le,
      mul_le_mul_of_nonneg_left hx hC.le]
  have hmono : M * log n ≤ M * log n * log (log n) := by
    have hp : 0 ≤ M * log n := by dsimp [M]; positivity
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy hp
  change |e - d * (log n) ^ 2| ≤ _
  rw [abs_le] at hs herr ⊢
  constructor <;> nlinarith only [hs.1, hs.2, herr.1, herr.2, hbase, hmono,
    log_natCast_nonneg (k + 1)]

/-- **Independent-set mean at a proposed class size.** For nonnegative integers $n,t$, this is
$\mu_t(n)=\binom nt 2^{-\binom t2}$, the expected number of independent $t$-subsets in the
uniform labeled graph on $n$ vertices.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, definition of the independent-set mean before Lemma 3.1)][heckelPanagiotou2024],
specialized to independent edge probability $1/2$. -/
@[expose] public noncomputable def setMean (n t : ℕ) : ℝ := n.choose t / (2 : ℝ) ^ t.choose 2

/-- **Upper exponential estimate for the independent-set mean.** For positive $n,t$, the
expected number of independent $t$-sets is at most
$\exp(t(\log n+1-\log t-(\log2)(t-1)/2))$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale.
The elementary estimates here are for the stated independent-edge cutoffs. -/
public theorem setMean_le_exp {n t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    setMean n t ≤ exp (t * (log n + 1 - log t - log 2 / 2 * (t - 1 : ℝ))) := by
  have he := Nat.choose_le_pow_div (α := ℝ) t n
  refine (div_le_div_of_nonneg_right he (by positivity : (0 : ℝ) ≤ 2 ^ t.choose 2)).trans ?_
  have hpos : (0 : ℝ) < ((n : ℝ) ^ t / t.factorial) / 2 ^ t.choose 2 := by positivity
  rw [← log_le_log_iff hpos (exp_pos _), log_exp,
    log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_pow, Nat.cast_choose_two ℝ]
  have hfac := Stirling.le_log_factorial_stirling ht.ne'
  have hpi : 0 ≤ log (2 * Real.pi) := log_nonneg (by linarith [Real.pi_gt_three])
  nlinarith only [hfac, log_natCast_nonneg t, hpi]

/-- **Adjacent independent-set means.** For uniform labeled graphs on $n$ vertices, the expected
counts $\mu_t$ of independent sets of size $t$ satisfy
$\mu_{t+1}(t+1)2^t=\mu_t\max(n-t,0)$, including the endpoints where the next size cannot occur.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale.
The elementary estimates here are for the stated independent-edge cutoffs. -/
public theorem setMean_succ (n t : ℕ) :
    setMean n (t + 1) * (t + 1 : ℕ) * 2 ^ t = setMean n t * ↑(n - t) := by
  have he : (n.choose (t + 1) : ℝ) * (t + 1 : ℕ) = n.choose t * (n - t : ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq n t
  unfold setMean
  rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
  field_simp
  linear_combination he

private theorem close_lower : ∀ᶠ n : ℕ in atTop, 19 / 20 * d * log n ≤ (aFloor n : ℝ) := by
  obtain ⟨B, hB, hb⟩ := scale_control
  have hsmall := logs_top.eventually (Real.isLittleO_log_id_atTop.bound
    (show 0 < d / (20 * B) by positivity [dpos]))
  filter_upwards [hb, hsmall] with n hn hs
  have hl := (abs_le.mp hn.2.2.1).1
  have hx : 0 ≤ log n := log_natCast_nonneg n
  have hy : 0 ≤ log (log n) := by linarith [hn.1]
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy] at hs
  have he : B * log (log n) ≤ d / 20 * log n := calc
    _ ≤ B * (d / (20 * B) * log n) := mul_le_mul_of_nonneg_left hs hB.le
    _ = _ := by field_simp
  linarith

/-- **First-moment errors for the two cutoff regimes.** For all sufficiently large integers $n$,
put $a=\lfloor\alpha_0(n)\rfloor$ and $\mu_t=\binom nt 2^{-\binom t2}$. Then
$\mu_{a+1}\le\sqrt n$, and if $\mu_{a-1}<n^{21/20}$ then $\mu_a\le\sqrt n$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale.
The elementary estimates here are for the stated independent-edge cutoffs. -/
public theorem phase_independent_means : ∀ᶠ n : ℕ in atTop,
    let a := ⌊alphaReal n⌋₊
    setMean n (a + 1) ≤ (n : ℝ) ^ (1 / 2 : ℝ) ∧
      (setMean n (a - 1) < (n : ℝ) ^ (21 / 20 : ℝ) → setMean n a ≤ (n : ℝ) ^ (1 / 2 : ℝ)) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hd : d < 4 := (div_lt_iff₀ h2).mpr (by linarith [Real.log_two_gt_d9])
  filter_upwards [close_lower, logs_top.eventually_ge_atTop 10,
    alphaFloor_tendsto.eventually_ge_atTop 1, eventually_ge_atTop 2] with n hbound hx ha1 hn2
  intro a
  change 19 / 20 * d * log n ≤ (a : ℝ) at hbound
  change 1 ≤ a at ha1
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hy : 0 < d * log n := mul_pos dpos (by linarith)
  have ht : 0 < ((a + 1 : ℕ) : ℝ) := by positivity
  constructor
  · let t := a + 1
    have hf : c * (alphaReal n - 1) = log n - log (d * log n) + 1 := by
      unfold alphaReal
      change c * (d * _ + 1 - 1) = _
      rw [add_sub_cancel_right, ← mul_assoc, cd, one_mul]
    have hc0 : 0 ≤ c := (half_pos h2).le
    have hlu := Nat.lt_floor_add_one (alphaReal n)
    change alphaReal n < (a : ℝ) + 1 at hlu
    have hcl : log n - log (d * log n) + 1 ≤ c * ((t : ℝ) - 1) := by
      rw [← hf]; apply mul_le_mul_of_nonneg_left _ hc0
      dsimp [t]; push_cast; linarith
    refine (setMean_le_exp (by omega : 0 < n) (Nat.succ_pos a)).trans ?_
    rw [Real.rpow_def_of_pos hn]
    apply exp_le_exp.mpr
    have hlog := log_le_sub_one_of_pos (div_pos hy ht)
    rw [log_div hy.ne' ht.ne'] at hlog
    have haux : ((d * log n) / t - 1) * t = d * log n - t := by
      rw [sub_mul, div_mul_cancel₀ _ (show (t : ℝ) ≠ 0 from ht.ne'), one_mul]
    have hcap : d * log n - t ≤ log n / 2 := by
      dsimp [t]; push_cast
      nlinarith only [hbound, mul_le_mul_of_nonneg_right hd.le (log_natCast_nonneg n), hx]
    change (t : ℝ) * (log n + 1 - log t - c * ((t : ℝ) - 1)) ≤ log n * (1/2)
    nlinarith only [mul_le_mul_of_nonneg_left hcl ht.le, mul_le_mul_of_nonneg_right hlog ht.le,
      haux, hcap]
  · intro hlow
    let s := a - 1
    have hsa : s + 1 = a := Nat.sub_add_cancel ha1
    have hpow : (n : ℝ) ^ (31 / 20 : ℝ) ≤ 2 ^ s := by
      rw [Real.rpow_def_of_pos hn, ← exp_log (show 0 < (2 : ℝ) ^ s by positivity), log_pow,
        exp_le_exp]
      change _ ≤ ((a - 1 : ℕ) : ℝ) * log 2
      rw [Nat.cast_sub ha1, Nat.cast_one]
      have he : d * log 2 = 2 := div_mul_cancel₀ _ h2.ne'
      nlinarith only [mul_le_mul_of_nonneg_right hbound h2.le, Real.log_two_lt_d9,
        congrArg (· * log n) he, hx]
    have hnn : 0 ≤ setMean n (s + 1) := by unfold setMean; positivity
    have hsnon : 0 ≤ setMean n s := by unfold setMean; positivity
    rw [← hsa]
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ s by positivity)
    calc
      _ ≤ setMean n (s + 1) * (s + 1 : ℕ) * 2 ^ s := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 : (1 : ℝ) ≤ (s + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 s
        simpa using mul_le_mul_of_nonneg_left h1 hnn
      _ = _ := setMean_succ n s
      _ ≤ n ^ (21 / 20 : ℝ) * (n : ℝ) := mul_le_mul hlow.le
        (by exact_mod_cast Nat.sub_le n s) (by positivity) (Real.rpow_nonneg hn.le _)
      _ = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (31 / 20 : ℝ) := by
        rw [← Real.rpow_add hn, show (1 / 2 + 31 / 20 : ℝ) = 21 / 20 + 1 by norm_num,
          Real.rpow_add_one hn.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hn.le _)

/-- **Cutoff shift at a varying fractional phase.** Let $j\in\{0,1\}$, $a=\lfloor\alpha_0(n)\rfloor$
and $x=\alpha_0(n)-a$. Suppose the integer sequence $k=k(n)$ is eventually positive and
$\alpha_0(n)-1-2/\log2-n/k$ tends to zero. Then
$(L(n,k,a-j)-L(n,k,a-j-1))/k-C_j(x)$ tends to zero along all integers $n$. No convergence of the
fractional phases $x$ is required.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale.
The elementary estimates here are for the stated independent-edge cutoffs. -/
public theorem cutoff_difference_at_fractional_phase {j : ℕ} (hj : j ≤ 1) (k : ℕ → ℕ)
    (hk : ∀ᶠ n in atTop, 0 < k n)
    (hmean : Tendsto (fun n : ℕ => alphaReal n - (1 + 2 / log 2) - n / (k n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => let a := ⌊alphaReal n⌋₊
      (saddleLog n (k n) (a - j) - saddleLog n (k n) (a - (j + 1))) / k n -
        DiscreteGaussian.cutoffCost j (alphaReal n - a)) atTop (𝓝 0) := by
  obtain ⟨D, hD, hcost⟩ := DiscreteGaussian.cutoffCost_mean_stability hj
  have hd : (8 / 3 : ℝ) ≤ d := (le_div_iff₀ (log_pos (by norm_num))).mpr
    (by linarith [Real.log_two_lt_d9])
  have hd' : d ≤ 3 := (div_le_iff₀ (log_pos (by norm_num))).mpr (by linarith [Real.log_two_gt_d9])
  rw [Metric.tendsto_nhds] at hmean ⊢
  intro ε hε
  have happrox := alphaFloor_tendsto.eventually (cutoff_difference_uniform hj (half_pos hε))
  filter_upwards [happrox, hk, alphaFloor_tendsto.eventually_ge_atTop 1,
    hmean (min (1 / 8) (ε / (2 * D))) (lt_min (by norm_num) (by positivity))] with n ha hk' h0 hdel
  let a := aFloor n
  let x := alphaReal n - a
  let T := (a : ℝ) - n / (k n : ℝ)
  have hα : 0 ≤ alphaReal n := by
    by_contra! hneg
    have hz := Nat.floor_eq_zero.mpr (show alphaReal n < 1 by linarith)
    omega
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le hα), by
    dsimp only [x, a, aFloor]; linarith [Nat.lt_floor_add_one (alphaReal n)]⟩
  rw [Real.dist_eq, sub_zero] at hdel
  have he : T - (1 + d - x) = alphaReal n - (1 + 2 / log 2) - n / (k n : ℝ) := by
    dsimp only [T, d, x]; ring
  rw [← he] at hdel
  have hnear := abs_lt.mp (lt_min_iff.mp hdel).1
  have hT : T ∈ Icc (5 / 2 : ℝ) 5 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 := abs_lt.mp (ha n (k n) hk' T rfl hT)
  have h2 := abs_le.mp (hcost x hx T hT)
  have h3 := (lt_div_iff₀ (show 0 < 2 * D by positivity)).mp (lt_min_iff.mp hdel).2
  rw [Real.dist_eq, sub_zero, abs_lt]
  change -ε < (saddleLog n (k n) (a - j) - saddleLog n (k n) (a - (j + 1))) / k n -
    DiscreteGaussian.cutoffCost j x ∧ _
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3]

/-- **Scale of the integer cutoff.** With $d=2/\log2$ and $a=\lfloor\alpha_0(n)\rfloor$, there
is a constant $B>0$ such that eventually $\log\log n,\log n\ge1$,
$|a-d\log n|\le B\log\log n$ and $(d/2)\log n\le a\le 2d\log n$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale.
The elementary estimates here are for the stated independent-edge cutoffs. -/
public theorem alpha_scale_control : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
    1 ≤ log (log n) ∧ 1 ≤ log n ∧ |(⌊alphaReal n⌋₊ : ℝ) - 2 / log 2 * log n| ≤ B * log (log n) ∧
    (2 / log 2 / 2) * log n ≤ ⌊alphaReal n⌋₊ ∧ (⌊alphaReal n⌋₊ : ℝ) ≤ 2 * (2 / log 2) * log n :=
  scale_control

/-- **A coarse lower bound for the integer independent-set scale.** For all sufficiently large
integers $n$, $\lfloor\alpha_0(n)\rfloor\ge(19/20)(2/\log2)\log n$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale.
The elementary estimates here are for the stated independent-edge cutoffs. -/
public theorem alpha_lower_nineteen_twentieths : ∀ᶠ n : ℕ in atTop,
    19 / 20 * (2 / log 2) * log n ≤ (⌊alphaReal n⌋₊ : ℝ) := close_lower

end SimpleGraph.BoundedColoring
