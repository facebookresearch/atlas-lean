/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.ScrambledActivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real Filter Topology

private theorem draw_comparison {s v : ℕ} (hv : v ≤ s) (j : ℕ) (hj : j ≤ v) :
    s ^ j * v.descFactorial j ≤ v ^ j * s.descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjv : j ≤ v := by omega
    have hjs := hjv.trans hv
    have he : s * (v-j) ≤ v * (s-j) := by
      have hz := Nat.mul_le_mul_right j hv
      nlinarith only [hz, congrArg (s * ·) (Nat.sub_add_cancel hjv),
        congrArg (v * ·) (Nat.sub_add_cancel hjs)]
    have h := Nat.mul_le_mul (ih hjv) he
    simpa only [pow_succ, Nat.descFactorial_succ, mul_assoc, mul_comm, mul_left_comm] using h

/-- **Uniform fourth-price bound for sampling without replacement.** For integers $0\le v\le s$,
$(s)_v\ge (s/4)^v$, including drawing the entire set. This bound does not replace $(s)_v$ by
$s^v$ nor require an upper bound on the sampled fraction.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
The inequality or limit above is derived here as an auxiliary estimate. -/
public theorem quarter_pow_le_falling {s v : ℕ} (hv : v ≤ s) :
    ((s : ℝ) / 4) ^ v ≤ s.descFactorial v := by
  obtain rfl | hp := Nat.eq_zero_or_pos v
  · simp
  have hv' := Nat.cast_pos (α := ℝ) |>.mpr hp
  have h4 : (1 : ℝ) ≤ log 4 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]; norm_num only [Nat.cast_ofNat]
    linarith [log_two_gt_d9]
  have hfac : (v : ℝ)^v ≤ (4 : ℝ)^v * v.factorial := by
    rw [← log_le_log_iff (pow_pos hv' _) (by positivity), log_pow, log_mul (by positivity)
      (by positivity), log_pow]
    nlinarith only [(factorial_log_remainder v).1, mul_le_mul_of_nonneg_left h4 hv'.le]
  have h := draw_comparison hv v le_rfl
  rw [Nat.descFactorial_self] at h
  have hh : (s : ℝ)^v * v.factorial ≤ (v : ℝ)^v * s.descFactorial v := by exact_mod_cast h
  rw [div_pow, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.factorial_pos v) : (0 : ℝ) < v.factorial)
  have hm := mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg (α := ℝ) (s.descFactorial v))
  nlinarith only [hh, hm]

private abbrev vol (h : Multiset (ℕ × ℕ × ℕ)) := (h.map (fun k => k.2.2)).sum
private noncomputable abbrev w (n : ℕ) := retainedWidth n
private noncomputable abbrev a (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev d (n : ℕ) := 2 * w n + 2
private noncomputable abbrev e (n : ℕ) := 2 * ⌊(log n)^3⌋₊ * a n
private noncomputable abbrev K (n : ℕ) (r : Multiset ℕ) :=
  scrambledTypes r (a n - w n) (w n) (phaseCap n - 1)

open scoped Classical in
/-- **Allowed middle histograms.** For a residual profile $r$ on a subset of $n$ labeled
vertices, keep histograms arising from block families on the ambient vertices, supported on the
allowed scrambled types, and satisfying $D_h\le (2w+2)|h|+2\lfloor(\log n)^3\rfloor A$.
Here $w=\lceil8\sqrt{\log n}\rceil$, $A=\lfloor\alpha_0(n)\rfloor$, and $D_h$ is the sum of
intersection sizes recorded in $h$, with multiplicity. Unlike the scrambled restriction, this
does not impose a price close to $n$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public noncomputable def middleHistograms (n : ℕ) (r : Multiset ℕ) :=
  let w := retainedWidth n
  let a := ⌊alphaReal n⌋₊
  let K := scrambledTypes r (a - w) w (phaseCap n - 1)
  let all := (univ : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n)))).image
    (fun z => blockOverlapHistogram z.1 z.2)
  all.filter (fun h => h.toFinset ⊆ K ∧ (h.map (fun k => k.2.2)).sum ≤
    (2 * w + 2) * h.card + 2 * ⌊(log n)^3⌋₊ * a)

private noncomputable abbrev X (n : ℕ) := log n
private theorem absorb {g : ℝ} (hg : 1 ≤ g) : ∀ᶠ n : ℕ in atTop,
    g ^ e n * exp (g ^ d n * (1024 * (X n)^2 + 1)) ≤ exp ((n : ℝ)^(1/2 : ℝ)) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hg0 := zero_lt_one.trans_le hg
  have hl := log_nonneg hg
  obtain ⟨_, _, hscale⟩ := alpha_scale_control
  have hlog (k : ℕ) (c : ℝ) : ∀ᶠ n : ℕ in atTop, c * X n ^ k ≤ (n : ℝ)^(1/8 : ℝ) := by
    have hc' : 0 < 1 / (|c| + 1) := by positivity
    have h := ht.eventually ((isLittleO_log_rpow_rpow_atTop (k : ℝ)
      (by norm_num : (0 : ℝ) < 1/8)).bound hc')
    filter_upwards [h] with n hn
    simp only [Real.norm_eq_abs, rpow_natCast, abs_of_nonneg (pow_nonneg (log_natCast_nonneg n) k),
      abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) _)] at hn
    have hbound := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ |c| + 1)
    rw [← mul_assoc, mul_one_div_cancel (by positivity : |c| + 1 ≠ 0), one_mul] at hbound
    exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self c] : c ≤ |c|+1)
      (pow_nonneg (log_natCast_nonneg _) _)).trans hbound
  have hn2 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp ht).eventually_ge_atTop 2
  filter_upwards [retainedWidth_sublinear (by positivity : 0 < 128 * (|log g|+1)),
    hscale, hlog 4 (16 * log g), hlog 2 1025, hn2, eventually_ge_atTop 1] with n hw hs h4 h2 hn2 hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hX := hs.2.1
  have hL : 2/log 2 ≤ (4 : ℝ) := (div_le_iff₀ (log_pos (by norm_num))).mpr
    (by linarith [log_two_gt_d9])
  have hA : (a n : ℝ) ≤ 8 * X n := by
    nlinarith only [hs.2.2.2.2, mul_le_mul_of_nonneg_right hL (log_natCast_nonneg n)]
  have hstep : g ^ d n ≤ (n : ℝ)^(1/8 : ℝ) := by
    rw [← log_le_log_iff (pow_pos hg0 _) (rpow_pos_of_pos hn0 _), log_pow, log_rpow hn0]
    dsimp only [d]; push_cast; rw [abs_of_nonneg hl] at hw
    change 128 * (log g + 1) * ((w n : ℝ) + 1) ≤ a n at hw
    nlinarith only [hw, hA, Nat.cast_nonneg (α := ℝ) (w n)]
  have hE : (e n : ℝ) * log g ≤ (n : ℝ)^(1/8 : ℝ) := by
    dsimp only [e]; push_cast
    have hh := mul_le_mul (Nat.floor_le (pow_nonneg (log_natCast_nonneg n) 3)) hA
      (Nat.cast_nonneg (α := ℝ) (a n)) (pow_nonneg (log_natCast_nonneg n) 3)
    nlinarith only [mul_le_mul_of_nonneg_right hh hl, h4]
  have hsm : 1024 * (X n)^2 + 1 ≤ (n : ℝ)^(1/8 : ℝ) := by
    linarith only [h2, one_le_pow₀ hX (n := 2)]
  have hprod := mul_le_mul hstep hsm (by positivity) (rpow_nonneg hn0.le _)
  rw [← rpow_add hn0, show (1/8 + 1/8 : ℝ) = 1/4 by norm_num] at hprod
  rw [← exp_log (pow_pos hg0 (e n)), log_pow, ← exp_add, exp_le_exp]
  have hmono := rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/8 : ℝ) ≤ 1/4)
  change 2 ≤ (n : ℝ)^(1/4 : ℝ) at hn2
  have hsquare : (n : ℝ)^(1/2 : ℝ) = ((n : ℝ)^(1/4 : ℝ))^2 := by
    rw [← rpow_natCast _ 2, ← rpow_mul hn0.le]; norm_num
  rw [hsquare]
  nlinarith only [hE, hprod, hmono, mul_nonneg (sub_nonneg.mpr hn2) (rpow_nonneg hn0.le (1/4 : ℝ))]

/-- **Uniform residual weight over a macroscopic remainder.** Fix $0<\delta\le1$. For every
large $n$, a residual set $s$ with $|s|\ge\delta n$ and a complete residual profile $r$ on $s$
of at most $n$ classes of sizes up to the phase maximum have residual moment at most
$\exp(\sqrt n)$ when restricted to the allowed middle histograms. The denominator is the
square of the number of unordered profile realizations.
If there is no such realization, the denominator and the empty numerator are zero, and the
residual moment is zero.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The reduced-price bound on the residual average is derived here. -/
public theorem middle_residual_weight {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : Finset (Fin n)) (r : Multiset ℕ), r.sum = s.card →
    δ * n ≤ s.card → r.card ≤ n → (∀ u ∈ r, u ≤ phaseCap n - 1) →
    residualPairWeight s r (fun A B => blockOverlapHistogram A B ∈ middleHistograms n r) ≤
      exp ((n : ℝ) ^ (1 / 2 : ℝ)) := by
  let g := 4 / δ
  have hg : 1 ≤ g := (le_div_iff₀ hδ).mpr (by linarith)
  filter_upwards [absorb hg, scrambled_activity_sum, eventually_ge_atTop 1] with n ha hact hn
  intro s r hm hmass hcard hsize
  let q := 999/1000 * (n : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hp : q / g ≤ s.card / 4 := by
    dsimp only [g, q]; rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right (by norm_num)]
    nlinarith only [hmass, mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) n)]
  apply (residual_weight_le_histogram_sum s r hm _).trans
  apply (reduced_price_histogram_sum s.card r hq hg (d n) (e n) (K n r) (middleHistograms n r)
    (fun _ hh => (mem_filter.mp hh).2.1) (fun _ hh => (mem_filter.mp hh).2.2)
    (fun h _ hv => (pow_le_pow_left₀ (div_nonneg hq.le (zero_le_one.trans hg)) hp _).trans
      (quarter_pow_le_falling hv))).trans
  apply le_trans _ ha
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans hg) _)
  apply exp_le_exp.mpr; apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans hg) _)
  exact hact r q (hm.trans_le (by simpa using s.card_le_univ)) hcard hsize le_rfl

end SimpleGraph.BoundedColoring
