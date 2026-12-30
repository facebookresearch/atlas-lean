/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.ThresholdScale
public import MathlibExt.Combinatorics.Erdos625.ProfileRounding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open DiscreteGaussian Real Set Filter Topology

/-- **Retained width of the Gaussian deficit profile.** For $n\ge1$ this is
$w_n=\lceil8\sqrt{\log n}\rceil$. At $n=0$ the value is zero.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The formula above defines the version used here. -/
@[expose] public noncomputable def retainedWidth (n : ℕ) := ⌈8 * sqrt (log n)⌉₊

private noncomputable abbrev aN (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev c : ℝ := log 2 / 2

private theorem widths (R : ℝ) : ∀ᶠ n : ℕ in atTop, 2 ≤ retainedWidth n ∧
    16 * retainedWidth n ≤ aN n ∧ aN n ≤ n ∧ 2 * R ≤ c * retainedWidth n := by
  have hx := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hy := Real.tendsto_sqrt_atTop.comp hx
  obtain ⟨_, _, hscale⟩ := alpha_scale_control
  have hlog := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 10)
  filter_upwards [hscale, hy.eventually_ge_atTop 256, hy.eventually_ge_atTop R,
    hlog, eventually_ge_atTop 1] with n h hn hR hlog hn1
  change 256 ≤ sqrt (log n) at hn
  change R ≤ sqrt (log n) at hR
  change log n / (n : ℝ) < 1 / 10 at hlog
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsq := Real.sq_sqrt (log_natCast_nonneg n)
  have hle := Nat.le_ceil (8 * sqrt (log n))
  have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * sqrt (log n))
  change 8 * sqrt (log n) ≤ (retainedWidth n : ℝ) at hle
  change (retainedWidth n : ℝ) < _ at hlt
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hdl : (2 : ℝ) ≤ 2 / log 2 := (le_div_iff₀ h2).mpr (by linarith [Real.log_two_lt_d9])
  have hdu : (2 : ℝ) / log 2 ≤ 4 := (div_le_iff₀ h2).mpr (by linarith [Real.log_two_gt_d9])
  have hcl : (1/4 : ℝ) ≤ c := by dsimp only [c]; linarith [Real.log_two_gt_d9]
  refine ⟨by exact_mod_cast (show (2 : ℝ) ≤ retainedWidth n by linarith), ?_, ?_, ?_⟩
  · exact_mod_cast (show 16 * (retainedWidth n : ℝ) ≤ aN n by
      nlinarith only [hlt, hsq, mul_le_mul_of_nonneg_right hn (sqrt_nonneg (log n)),
        mul_le_mul_of_nonneg_right hdl (log_natCast_nonneg n), h.2.2.2.1, hn])
  · exact_mod_cast (show (aN n : ℝ) ≤ n by
      nlinarith only [h.2.2.2.2, (div_lt_iff₀ hn0).mp hlog,
        mul_le_mul_of_nonneg_right hdu (log_natCast_nonneg n)])
  · nlinarith only [hle, hR, mul_le_mul_of_nonneg_right hcl
      (Nat.cast_nonneg (α := ℝ) (retainedWidth n))]

private theorem tail_bound {n k a j : ℕ} {R D : ℝ} {p : ℕ → ℝ} (hD : 0 < D) (hDn : D < n)
    (hkn : k ≤ n) (han : a ≤ n) (hh : j ≤ retainedWidth n)
    (hw : 2 * R ≤ c * retainedWidth n) (hp : ∀ i ∈ Finset.Ico j a,
      p i ≤ D * exp (R * i - c * (i : ℝ) ^ 2)) :
    ∑ i ∈ Finset.Ico (retainedWidth n + 1) a, ((i : ℝ) - retainedWidth n) * (k * p i) < 1 := by
  have hn : (0 : ℝ) < n := hD.trans hDn
  have hcl : (1 / 4 : ℝ) ≤ c := by dsimp only [c]; linarith [Real.log_two_gt_d9]
  have hcp : 0 < c := by linarith
  let U := Finset.Ico (retainedWidth n + 1) a
  have hU : U.card ≤ n := by rw [Nat.card_Ico]; omega
  have bound (i : ℕ) (hi : i ∈ U) : exp (R * i - c * (i : ℝ) ^ 2) ≤ ((n : ℝ)^4)⁻¹ := by
    have hl := (Finset.mem_Ico.mp hi).1
    have hwidth := Nat.le_ceil (8 * sqrt (log n))
    change _ ≤ (retainedWidth n : ℝ) at hwidth
    have hi' : (retainedWidth n : ℝ) ≤ i := by exact_mod_cast (by omega : retainedWidth n ≤ i)
    have hsq : (8 * sqrt (log n))^2 ≤ (i : ℝ) ^ 2 := by gcongr; linarith
    rw [mul_pow, Real.sq_sqrt (log_natCast_nonneg n)] at hsq
    have hci : 2 * R ≤ c * i := hw.trans (mul_le_mul_of_nonneg_left hi' hcp.le)
    rw [← exp_log hn, ← exp_nat_mul, ← exp_neg, exp_le_exp]
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_right hci (Nat.cast_nonneg (α := ℝ) i), hsq,
      mul_le_mul_of_nonneg_right hcl (sq_nonneg (i : ℝ)), log_natCast_nonneg n]
  have hterm (i : ℕ) (hi : i ∈ U) : ((i : ℝ) - retainedWidth n) * (k * p i) ≤
      n * ((n : ℝ) * (D * ((n : ℝ)^4)⁻¹)) := by
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hi
    have hp' := (hp i (Finset.mem_Ico.mpr ⟨by omega, hr⟩)).trans
      (mul_le_mul_of_nonneg_left (bound i hi) hD.le)
    have hkk : (k : ℝ) * p i ≤ n * (D * ((n : ℝ)^4)⁻¹) :=
      (mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg k)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) (by positivity))
    have hri : (retainedWidth n : ℝ) ≤ i := by exact_mod_cast (by omega : retainedWidth n ≤ i)
    have hin : (i : ℝ) ≤ n := by exact_mod_cast hr.le.trans han
    exact (mul_le_mul_of_nonneg_left hkk (sub_nonneg.mpr hri)).trans
      (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (retainedWidth n)])
        (by positivity))
  calc
    _ ≤ ∑ _ ∈ U, (n : ℝ) * (n * (D * ((n : ℝ)^4)⁻¹)) := Finset.sum_le_sum hterm
    _ = (U.card : ℝ) * (n * (n * (D * ((n : ℝ)^4)⁻¹))) := by simp
    _ ≤ n * (n * (n * (D * ((n : ℝ)^4)⁻¹))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hU) (by positivity)
    _ = D / n := by field_simp
    _ < 1 := (div_lt_one hn).mpr hDn

/-- **Integer Gibbs profiles with exact size and class count.** For a fixed $j\in\{0,1,2\}$,
there are constants $R,D>0$ with the following property for all sufficiently large $n$. Write
$a=\lfloor\alpha_0(n)\rfloor$ and $w=\lceil8\sqrt{\log n}\rceil$. For every $1\le k\le n$ with
$T=a-n/k\in[5/2,5]$, there is a minimizing tilt $u\in[-R,R]$ and an integer count $y_i$ for
classes of size $a-i$. All counts vanish outside $j\le i\le w$, these classes have size at least
two, $\sum y_i=k$ and $\sum(a-i)y_i=n$. With $p_i$ the normalized finite Gibbs weights at $u$,
$\sum_{j\le i<a}|y_i-kp_i|\le2(w-j+1)$ and $p_i\le D\exp(Ri-(\log2)i^2/2)$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
Here integer class counts are chosen with exact mass and vertex count. -/
public theorem rounded_gibbs_profile {j : ℕ} (hj : j ≤ 2) : ∃ R D : ℝ, 0 < R ∧ 0 < D ∧
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ n →
      let a := ⌊alphaReal n⌋₊
      let T := a - n / (k : ℝ)
      T ∈ Icc (5 / 2 : ℝ) 5 → ∃ u ∈ Icc (-R) R, ∃ y : ℕ → ℕ,
        (finiteEntropy a j T = log (finitePartition a j u) - u * T ∧
          (∑ i ∈ Finset.Ico j a, finiteProbability a j u i) = 1 ∧
          (∑ i ∈ Finset.Ico j a, (i : ℝ) * finiteProbability a j u i) = T) ∧
        (∀ i, i ∉ Finset.Icc j (retainedWidth n) → y i = 0) ∧
        (∀ i, y i ≠ 0 → 2 ≤ a - i) ∧
        (∑ i ∈ Finset.Ico j a, y i) = k ∧ (∑ i ∈ Finset.Ico j a, (a - i) * y i) = n ∧
        (∑ i ∈ Finset.Ico j a, |(y i : ℝ) - (k : ℝ) * finiteProbability a j u i|) ≤
          2 * (retainedWidth n - j + 1 : ℕ) ∧
        ∀ i ∈ Finset.Ico j a, finiteProbability a j u i ≤
          D * exp (R * i - log 2 / 2 * (i : ℝ) ^ 2) := by
  obtain ⟨R, D, hR, hD, hopt⟩ := finiteGibbs_optimizer hj
  refine ⟨R, D, hR, hD, ?_⟩
  filter_upwards [alphaFloor_tendsto.eventually hopt, widths R,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop D] with n hopt hw hDn
  intro k hk hkn a T hT
  obtain ⟨u, hu, he, hsum, hmean, hprob⟩ := hopt T hT
  let p := finiteProbability a j u
  let x (i : ℕ) := (k : ℝ) * p i
  have hjw : j ≤ retainedWidth n := hj.trans hw.1
  have hwa : retainedWidth n < a := by change _ < aN n; omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hnka : n ≤ k * a := by
    have hr : n / (k : ℝ) ≤ a := by dsimp only [T] at hT; linarith [hT.1]
    exact_mod_cast ((div_le_iff₀ hk').mp hr).trans_eq (mul_comm ..)
  have ht := tail_bound hD hDn hkn hw.2.2.1 hjw hw.2.2.2 (fun i hi => (hprob i hi).2)
  have hs : (∑ i ∈ Finset.Ico j a, x i) = (k : ℝ) := by
    dsimp only [x, p]; rw [← Finset.mul_sum, hsum, mul_one]
  have hm : (∑ i ∈ Finset.Ico j a, (i : ℝ) * x i) = ((k * a - n : ℕ) : ℝ) := by
    calc
      _ = (k : ℝ) * ∑ i ∈ Finset.Ico j a, (i : ℝ) * p i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp [x]; ring
      _ = _ := by rw [hmean, Nat.cast_sub hnka, Nat.cast_mul]; dsimp only [T]; field_simp
  obtain ⟨y, hy, hyk, hym, hdist⟩ := round_profile hjw hwa x
    (fun i hi => mul_nonneg hk'.le (hprob i hi).1) hs hm ht
  refine ⟨u, hu, y, ⟨he, hsum, hmean⟩, hy, fun i hi => ?_, hyk, ?_, hdist,
    fun i hi => (hprob i hi).2⟩
  · have hle := Finset.mem_Icc.mp (not_imp_comm.mp (hy i) hi)
    have h16 := hw.2.1
    change 16 * retainedWidth n ≤ a at h16
    omega
  · have htot : (∑ i ∈ Finset.Ico j a, (a - i) * y i) +
        (∑ i ∈ Finset.Ico j a, i * y i) = a * k := by
      rw [← Finset.sum_add_distrib, ← hyk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← add_mul, Nat.sub_add_cancel (Finset.mem_Ico.mp hi).2.le]
    rw [hym, mul_comm a k] at htot
    omega

/-- **Retained deficits versus the full cutoff.** For $a=\lfloor\alpha_0(n)\rfloor$ and
$w=\lceil8\sqrt{\log n}\rceil$, eventually $16w\le a$ along the positive integers.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale. -/
public theorem retainedWidth_le_alpha : ∀ᶠ n : ℕ in atTop, 16 * retainedWidth n ≤ ⌊alphaReal n⌋₊ :=
  (widths 0).mono fun _ h => h.2.1

end SimpleGraph.BoundedColoring
