/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace DiscreteGaussian

open Filter Real Set Topology

private noncomputable abbrev c : ℝ := log 2 / 2
private noncomputable abbrev w (i : ℕ) (u : ℝ) := exp (u * i - c * (i : ℝ) ^ 2)

/-- **Partition sum for a truncated discrete Gaussian.** For a nonnegative integer $j$ and real
$u$, this is $Z_j(u)=\sum_{i=j}^{\infty}\exp(ui-(\log 2)i^2/2)$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The formula above defines the version used here. -/
@[expose] public noncomputable def partition (j : ℕ) (u : ℝ) : ℝ :=
  ∑' r : ℕ, exp (u * (j + r : ℕ) - log 2 / 2 * ((j + r : ℕ) : ℝ) ^ 2)

private theorem cpos : 0 < c := half_pos (log_pos (by norm_num))

private theorem majorant (h r : ℕ) {u M : ℝ} (hu : u ≤ M) :
    ‖w (h + r) u‖ ≤ exp ((M + 1) ^ 2 / (4 * c)) * exp (-(r : ℝ)) := by
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, exp_le_exp]
  have hi : (r : ℝ) ≤ (h + r : ℕ) := by exact_mod_cast Nat.le_add_left r h
  have hprod := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (h + r))
  have hquad : (M + 1) * (h + r : ℕ) - c * ((h + r : ℕ) : ℝ) ^ 2 ≤
      (M + 1) ^ 2 / (4 * c) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) cpos)).mpr
    nlinarith [sq_nonneg (2 * c * (h + r : ℕ) - (M + 1))]
  linarith only [hi, hprod, hquad]

private theorem summable_weights (h : ℕ) (u : ℝ) : Summable fun r => w (h + r) u :=
  (summable_exp_neg_nat.mul_left (exp ((u + 1) ^ 2 / (4 * c)))).of_norm_bounded
    fun r => majorant h r le_rfl

/-- **Convergence of the Gaussian partition series.** For every nonnegative integer $j$ and
real $u$, the series of $\exp(ui-(\log 2)i^2/2)$ over integers $i\ge j$ converges to $Z_j(u)$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles. -/
public theorem hasSum_partition (j : ℕ) (u : ℝ) :
    HasSum (fun r : ℕ => exp (u * (j + r : ℕ) - log 2 / 2 * ((j + r : ℕ) : ℝ) ^ 2))
      (partition j u) := (summable_weights j u).hasSum

private theorem continuous_partition (h : ℕ) : Continuous (partition h) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hc : ContinuousOn (partition h) (Iic (u + 1)) :=
    continuousOn_tsum (fun r => by change ContinuousOn (w (h + r)) _; unfold w; fun_prop)
      (summable_exp_neg_nat.mul_left (exp ((u + 1 + 1) ^ 2 / (4 * c))))
      fun r _ hu => majorant h r hu
  exact hc.continuousAt (Iic_mem_nhds (by linarith))

private theorem w_le_partition (h r : ℕ) (u : ℝ) : w (h + r) u ≤ partition h u :=
  (summable_weights h u).le_tsum r fun _ _ => (exp_pos _).le

private theorem partition_pos (h : ℕ) (u : ℝ) : 0 < partition h u :=
  (exp_pos _).trans_le (w_le_partition h 0 u)

private theorem partition_head (h : ℕ) (u : ℝ) : partition h u = w h u + partition (h + 1) u := by
  simpa only [partition, Nat.add_zero, Nat.add_right_comm h 1, Nat.add_assoc] using
    (summable_weights h u).tsum_eq_zero_add

private noncomputable abbrev obj (h : ℕ) (T u : ℝ) := log (partition h u) - u * T

/-- **Entropy at prescribed mean.** For a nonnegative integer $j$ and a real target mean $T$,
this is $J_j(T)=\inf_{u\in\mathbb R}(\log Z_j(u)-uT)$, where
$Z_j(u)=\sum_{i=j}^{\infty}\exp(ui-(\log 2)i^2/2)$. An unbounded-below infimum is assigned
zero by convention.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The formula above defines the version used here. -/
@[expose] public noncomputable def entropy (h : ℕ) (T : ℝ) : ℝ :=
  ⨅ u : ℝ, log (partition h u) - u * T

private theorem obj_lower (h r : ℕ) (T u : ℝ) :
    u * (h + r : ℕ) - c * ((h + r : ℕ) : ℝ) ^ 2 - u * T ≤ obj h T u := by
  apply sub_le_sub_right
  simpa only [w, log_exp] using log_le_log (exp_pos _) (w_le_partition h r u)

private noncomputable abbrev radius (h : ℕ) : ℝ := 2 * (|log (partition h 0)| + 81 * c + 1)

private theorem radius_pos (h : ℕ) : 0 < radius h := by
  unfold radius
  positivity [cpos]

private theorem outside_window {h : ℕ} (hh : h ≤ 2) {T u : ℝ} (hT : T ∈ Icc (5 / 2 : ℝ) 5)
    (hout : u ∉ Icc (-(radius h)) (radius h)) : obj h T 0 ≤ obj h T u := by
  have hh' : (h : ℝ) ≤ 2 := by exact_mod_cast hh
  have hzero : obj h T 0 = log (partition h 0) := by simp [obj]
  rw [hzero]
  have hlog := le_abs_self (log (partition h 0))
  have hR := radius_pos h
  by_cases hleft : u < -(radius h)
  · have hu : 0 ≤ -u := by linarith
    have hlin := mul_nonneg hu (show 0 ≤ T - h - 1 / 2 by linarith [hT.1])
    have hcost : c * (h : ℝ) ^ 2 ≤ c * 2 ^ 2 := by gcongr
    have hl := obj_lower h 0 T u
    simp only [Nat.add_zero] at hl
    unfold radius at hleft
    nlinarith only [hl, hlin, hcost, hleft, hlog, cpos]
  · have hright : radius h < u := lt_of_not_ge fun hu => hout ⟨le_of_not_gt hleft, hu⟩
    have hu : 0 ≤ u := by linarith
    have hlin := mul_nonneg hu (show 0 ≤ ((h + 7 : ℕ) : ℝ) - T - 1 by
      push_cast; linarith [hT.2, Nat.cast_nonneg (α := ℝ) h])
    have hcost : c * ((h + 7 : ℕ) : ℝ) ^ 2 ≤ c * 9 ^ 2 := by gcongr; push_cast; linarith
    have hl := obj_lower h 7 T u
    unfold radius at hright
    nlinarith only [hl, hlin, hcost, hright, hlog, abs_nonneg (log (partition h 0)), cpos]

private noncomputable abbrev window (h : ℕ) := Icc (-(radius h)) (radius h)

private theorem exists_minimum {h : ℕ} (hh : h ≤ 2) {T : ℝ} (hT : T ∈ Icc (5 / 2 : ℝ) 5) :
    ∃ u ∈ window h, entropy h T = obj h T u ∧ ∀ v, obj h T u ≤ obj h T v := by
  have hz : (0 : ℝ) ∈ window h := ⟨neg_nonpos.mpr (radius_pos h).le, (radius_pos h).le⟩
  have hc := (continuous_partition h).log (fun u => (partition_pos h u).ne')
  have hcT : Continuous (obj h T) := hc.sub (continuous_id.mul continuous_const)
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hz⟩ (hcT.continuousOn (s := window h))
  have hyp (v : ℝ) : obj h T u ≤ obj h T v := by
    by_cases hv : v ∈ window h
    · exact hmin hv
    · exact (hmin hz).trans (outside_window hh hT hv)
  refine ⟨u, hu, ?_, hyp⟩
  exact le_antisymm (ciInf_le ⟨_, Set.forall_mem_range.mpr hyp⟩ u) (le_ciInf hyp)

private theorem continuousOn_entropy {h : ℕ} (hh : h ≤ 2) :
    ContinuousOn (entropy h) (Icc (5 / 2 : ℝ) 5) := by
  have hc : Continuous (fun p : ℝ × ℝ => obj h p.1 p.2) :=
    (((continuous_partition h).comp continuous_snd).log (fun p => (partition_pos h p.2).ne')).sub
      (continuous_snd.mul continuous_fst)
  have hcompact := isCompact_Icc.continuous_sInf (f := obj h)
    (K := window h) hc
  apply hcompact.continuousOn.congr
  intro T hT
  obtain ⟨u, hu, he, hl⟩ := exists_minimum hh hT
  have hleast : IsLeast (obj h T '' window h) (obj h T u) :=
    ⟨mem_image_of_mem _ hu, fun _ ⟨v, _, hv⟩ => hv ▸ hl v⟩
  exact he.trans hleast.csInf_eq.symm

private noncomputable abbrev ratio (j : ℕ) (u : ℝ) := exp (u - c * (2 * j + 1))

private theorem weight_succ (j : ℕ) (u : ℝ) : w (j + 1) u = ratio j u * w j u := by
  unfold w ratio
  rw [← exp_add]
  congr 1
  push_cast
  ring

private theorem ratio_succ (j : ℕ) (u : ℝ) : ratio (j + 1) u = ratio j u / 2 := by
  unfold ratio
  have he : u - c * (2 * ((j + 1 : ℕ) : ℝ) + 1) = u - c * (2 * j + 1) - log 2 := by
    unfold c
    push_cast
    ring
  rw [he, exp_sub, exp_log (by norm_num : (0 : ℝ) < 2)]

-- Shifting the tilt by log 2 shifts the quadratic Gaussian exponent by one index.
private theorem shift_partition (j : ℕ) (u : ℝ) :
    partition (j + 1) (u + log 2) = exp (u + c) * partition j u := by
  unfold partition
  rw [← tsum_mul_left]
  apply tsum_congr
  intro r
  rw [← exp_add]
  congr 1
  unfold c
  push_cast
  ring

private theorem tilt_step (j : ℕ) (u : ℝ) : partition (j + 1) (u + log 2) =
    2 ^ (j + 1) * (ratio j u * partition (j + 1) u + w (j + 1) u) := by
  have hp : (2 : ℝ) ^ (j + 1) = exp ((j + 1 : ℕ) * log 2) := by
    rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  have he : exp (u + c) = 2 ^ (j + 1) * ratio j u := by
    rw [hp, ratio, ← exp_add]
    congr 1
    unfold c
    push_cast
    ring
  rw [shift_partition, he, partition_head j u, weight_succ]
  ring

-- The first two weights alone control the tilt step when the boundary ratio is at most one.
private theorem tilt_step_le {j : ℕ} {u : ℝ} (hs : ratio j u ≤ 1) :
    partition (j + 1) (u + log 2) ≤ (2 ^ (j + 1) * (5 / 3)) * partition (j + 1) u := by
  let s := ratio j u
  let W := w (j + 1) u
  let Z := partition (j + 1) u
  have hs0 : 0 ≤ s := (exp_pos _).le
  have hW : 0 ≤ W := (exp_pos _).le
  have hl : (1 + s / 2) * W ≤ Z := by
    rw [show Z = W + partition ((j + 1) + 1) u from partition_head (j + 1) u]
    have hn := w_le_partition ((j + 1) + 1) 0 u
    simp only [Nat.add_zero, weight_succ (j + 1) u, ratio_succ] at hn
    change s / 2 * W ≤ _ at hn
    linarith
  change s ≤ 1 at hs
  have hf : 1 ≤ (5 / 3 - s) * (1 + s / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 4 + 3 * s by positivity)]
  have hb : s * Z + W ≤ 5 / 3 * Z := by
    nlinarith only [mul_le_mul_of_nonneg_right hf hW,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ 5 / 3 - s by linarith)]
  rw [tilt_step, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem ratio_gt_one_of_min {j : ℕ} (hj : j ≤ 1) {T u : ℝ} (hT : 2 ≤ T * log 2)
    (hm : ∀ v, obj (j + 1) T u ≤ obj (j + 1) T v) : 1 < ratio j u := by
  by_contra! hs
  have hp : (2 : ℝ) ^ (j + 1) ≤ 4 := by interval_cases j <;> norm_num
  have hexp : (4 : ℝ) * (5 / 3) < exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [Real.exp_one_gt_d9, sq_nonneg (exp 1 - 8 / 3)]
  have hfactor : (2 : ℝ) ^ (j + 1) * (5 / 3) < exp (T * log 2) :=
    (mul_le_mul_of_nonneg_right hp (by norm_num)).trans_lt (hexp.trans_le (exp_le_exp.mpr hT))
  have hg := (tilt_step_le hs).trans_lt (mul_lt_mul_of_pos_right hfactor (partition_pos (j + 1) u))
  have hlog := log_lt_log (partition_pos (j + 1) (u + log 2)) hg
  rw [log_mul (exp_pos _).ne' (partition_pos _ _).ne', log_exp] at hlog
  have hmin := hm (u + log 2)
  unfold obj at hmin
  linarith

private noncomputable abbrev meanAt (x : ℝ) := 1 + 2 / log 2 - x

private theorem mean_range {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    meanAt x ∈ Icc (5 / 2 : ℝ) 5 ∧ 2 ≤ meanAt x * log 2 := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hl : (5 / 2 : ℝ) ≤ 2 / log 2 := (le_div_iff₀ hp).mpr (by linarith [Real.log_two_lt_d9])
  have hu : (2 : ℝ) / log 2 ≤ 4 := (div_le_iff₀ hp).mpr (by linarith [Real.log_two_gt_d9])
  have hm := div_mul_cancel₀ (2 : ℝ) hp.ne'
  unfold meanAt
  exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩,
    by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) hp.le]⟩

/-- **Cost of raising the lower cutoff.** For a nonnegative integer $j$ and real $x$, set
$T=1+2/\log 2-x$. The cost is $C_j(x)=J_j(T)-J_{j+1}(T)$, where
$J_j(T)=\inf_u(\log Z_j(u)-uT)$ and
$Z_j(u)=\sum_{i\ge j}\exp(ui-(\log 2)i^2/2)$. An unbounded-below infimum is assigned zero.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The formula above defines the version used here. -/
@[expose] public noncomputable def cutoffCost (j : ℕ) (x : ℝ) : ℝ :=
  entropy j (1 + 2 / log 2 - x) - entropy (j + 1) (1 + 2 / log 2 - x)

private theorem cost_pointwise {j : ℕ} (hj : j ≤ 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < cutoffCost j x ∧ cutoffCost j x < log 2 := by
  let T := meanAt x
  obtain ⟨hT, hTl⟩ := mean_range hx
  obtain ⟨u, _, heu, hu⟩ := exists_minimum (show j ≤ 2 by omega) hT
  obtain ⟨v, _, hev, hv⟩ := exists_minimum (show j + 1 ≤ 2 by omega) hT
  change 0 < entropy j T - entropy (j + 1) T ∧ entropy j T - entropy (j + 1) T < log 2
  rw [heu, hev]
  constructor
  · have hZ : partition (j + 1) u < partition j u := by
      rw [partition_head j u]
      linarith [show 0 < w j u from exp_pos _]
    have hlog := log_lt_log (partition_pos _ _) hZ
    have hmin := hv u
    unfold obj at *
    linarith
  · have hs := ratio_gt_one_of_min hj hTl hv
    have hw : w j v < w (j + 1) v := by
      rw [weight_succ]
      simpa using mul_lt_mul_of_pos_right hs (show 0 < w j v from exp_pos _)
    have hle : w (j + 1) v ≤ partition (j + 1) v := w_le_partition (j + 1) 0 v
    have hZ : partition j v < 2 * partition (j + 1) v := by rw [partition_head j v]; linarith
    have hlog := log_lt_log (partition_pos _ _) hZ
    rw [log_mul (by norm_num) (partition_pos _ _).ne'] at hlog
    have hmin := hu v
    unfold obj at *
    linarith

/-- **Uniform strict Gibbs gaps for two successive cutoffs.** For each $j\in\{0,1\}$ the cost
$C_j(x)=J_j(T)-J_{j+1}(T)$, $T=1+2/\log 2-x$, attains its minimum and maximum on $[0,1]$.
The minimum is strictly positive and the maximum is strictly smaller than $\log 2$. Here
$J_j(T)=\inf_{u\in\mathbb R}(\log Z_j(u)-uT)$ and
$Z_j(u)=\sum_{i\ge j}\exp(ui-(\log 2)i^2/2)$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The present bounds compare adjacent lower cutoffs in a discrete Gaussian sum.
The strict bounds follow here by shifting the tilt by $\log 2$. -/
public theorem cutoffCost_extrema {j : ℕ} (hj : j ≤ 1) :
    ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1,
      0 < cutoffCost j a ∧ cutoffCost j b < log 2 ∧
        ∀ x ∈ Icc (0 : ℝ) 1, cutoffCost j a ≤ cutoffCost j x ∧ cutoffCost j x ≤ cutoffCost j b := by
  have hm : Continuous meanAt := by unfold meanAt; fun_prop
  have maps : MapsTo meanAt (Icc (0 : ℝ) 1) (Icc (5 / 2 : ℝ) 5) := fun _ hx => (mean_range hx).1
  have hc : ContinuousOn (cutoffCost j) (Icc (0 : ℝ) 1) :=
    ((continuousOn_entropy (show j ≤ 2 by omega)).comp hm.continuousOn maps).sub
      ((continuousOn_entropy (show j + 1 ≤ 2 by omega)).comp hm.continuousOn maps)
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  exact ⟨a, ha, b, hb, (cost_pointwise hj ha).1, (cost_pointwise hj hb).2,
    fun _ hx => ⟨hmin hx, hmax hx⟩⟩

private theorem entropy_lipschitz {j : ℕ} (hj : j ≤ 2) {S T : ℝ}
    (hS : S ∈ Icc (5 / 2 : ℝ) 5) (hT : T ∈ Icc (5 / 2 : ℝ) 5) :
    |entropy j S - entropy j T| ≤ radius j * |S - T| := by
  obtain ⟨u, hu, h1, hm⟩ := exists_minimum hj hS
  obtain ⟨v, hv, h2, hn⟩ := exists_minimum hj hT
  rw [h1, h2, abs_le]
  have hbound (w : ℝ) (hw : w ∈ window j) : |w * (S - T)| ≤ radius j * |S - T| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hw) (abs_nonneg _)
  have hupper := hm v
  have hlower := hn u
  unfold obj at *
  constructor <;> linarith only [hupper, hlower, (abs_le.mp (hbound u hu)).2,
    (abs_le.mp (hbound v hv)).1]

/-- **Stability of the limiting cutoff cost in the mean.** For each $j\in\{0,1\}$ there exists
$D>0$ such that for every $x\in[0,1]$ and every $T\in[5/2,5]$,
$|J_j(T)-J_{j+1}(T)-C_j(x)|\le D|T-(1+2/\log 2-x)|$. Here $C_j$ is the cost at the indicated
mean and $J_j$ is the entropy obtained from the truncated Gaussian partition sum.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The present bounds compare adjacent lower cutoffs in a discrete Gaussian sum. -/
public theorem cutoffCost_mean_stability {j : ℕ} (hj : j ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ T ∈ Icc (5 / 2 : ℝ) 5,
      |entropy j T - entropy (j + 1) T - cutoffCost j x| ≤ D * |T - (1 + 2 / log 2 - x)| := by
  refine ⟨radius j + radius (j + 1), add_pos (radius_pos _) (radius_pos _), ?_⟩
  intro x hx T hT
  have h1 := abs_le.mp (entropy_lipschitz (show j ≤ 2 by omega) hT (mean_range hx).1)
  have h2 := abs_le.mp (entropy_lipschitz (show j + 1 ≤ 2 by omega) hT (mean_range hx).1)
  change |entropy j T - entropy (j + 1) T - (entropy j (meanAt x) - entropy (j + 1) (meanAt x))| ≤
    (radius j + radius (j + 1)) * |T - meanAt x|
  rw [abs_le, add_mul]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

end DiscreteGaussian
