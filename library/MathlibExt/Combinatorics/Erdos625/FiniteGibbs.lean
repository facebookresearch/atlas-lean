/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.GibbsGap
public import MathlibExt.Combinatorics.Erdos625.SaddlePoint
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace DiscreteGaussian

open Filter Real Set Topology

private noncomputable abbrev c : ℝ := log 2 / 2
private noncomputable abbrev w (i : ℕ) (u : ℝ) := exp (u * i - c * (i : ℝ) ^ 2)
private noncomputable abbrev corr (a i : ℕ) : ℝ := a.descFactorial i / (a : ℝ) ^ i
private noncomputable abbrev cut (a i : ℕ) : ℝ := if i < a then corr a i else 0

/-- **Finite factorial correction to the Gaussian partition sum.** For nonnegative integers $a,j$
and real $u$, this is the sum of $((a)_i/a^i)\exp(ui-(\log 2)i^2/2)$ over $j\le i<a$, where
$(a)_i=a(a-1)\cdots(a-i+1)$. The empty sum is zero.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The formula above defines the version used here. -/
@[expose] public noncomputable def finitePartition (a j : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico j a, (a.descFactorial i / (a : ℝ) ^ i) *
    exp (u * i - log 2 / 2 * (i : ℝ) ^ 2)

private theorem cut_mem (a i : ℕ) : 0 ≤ cut a i ∧ cut a i ≤ 1 := by
  unfold cut
  split_ifs with h
  · have ha : 0 < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    refine ⟨by positivity, (div_le_one (pow_pos ha _)).mpr ?_⟩
    exact_mod_cast Nat.descFactorial_le_pow a i
  · norm_num

private theorem corr_tendsto (i : ℕ) : Tendsto (fun a => corr a i) atTop (𝓝 1) := by
  induction i with
  | zero => simp [corr]
  | succ i ih =>
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ))
    have h := ht.mul ih
    rw [sub_zero, one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop i] with a ha
    have hpos : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    simp only [corr, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub ha.le, pow_succ]
    field_simp

private theorem cut_tendsto (i : ℕ) : Tendsto (fun a => cut a i) atTop (𝓝 1) := by
  apply (corr_tendsto i).congr'
  filter_upwards [eventually_gt_atTop i] with a ha
  simp [cut, ha]

private theorem hasSum_finite (a j : ℕ) (u : ℝ) :
    HasSum (fun r => cut a (j + r) * w (j + r) u) (finitePartition a j u) := by
  classical
  rw [finitePartition, Finset.sum_Ico_eq_sum_range]
  convert! hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range (a - j))
    (f := fun r : ℕ =>
    cut a (j + r) * w (j + r) u) (fun r hr => by
      have h : ¬j + r < a := by have h' := Finset.mem_range.not.mp hr; omega
      simp [cut, h]) using 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have h : j + r < a := by have h' := Finset.mem_range.mp hr; omega
  simp [cut, h]

private theorem part_le (a j : ℕ) (u : ℝ) : finitePartition a j u ≤ partition j u :=
  hasSum_le (fun r => by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (cut_mem a (j + r)).2
      (show 0 ≤ w (j + r) u from (exp_pos _).le)) (hasSum_finite a j u) (hasSum_partition j u)

private theorem pointwise_partition (j : ℕ) (u : ℝ) :
    Tendsto (fun a => finitePartition a j u) atTop (𝓝 (partition j u)) := by
  have hsum := (hasSum_partition j u).summable
  have h := tendsto_tsum_of_dominated_convergence (f := fun a r => cut a (j + r) * w (j + r) u)
    (g := fun r => w (j + r) u) (bound := fun r => w (j + r) u) hsum
    (fun r => by simpa only [one_mul] using (cut_tendsto (j + r)).mul_const (w (j + r) u))
    (Eventually.of_forall fun a r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cut_mem _ _).1 (exp_pos _).le)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (cut_mem _ _).2 (exp_pos _).le)
  simpa only [(hasSum_partition j u).tsum_eq, fun a => (hasSum_finite a j u).tsum_eq] using h

/-- **Uniform convergence of the finite Gaussian partition sums.** Fix a nonnegative integer $j$
and a real number $M$. On the whole half-line $u\le M$, the finite partition sums
$\sum_{j\le i<a}((a)_i/a^i)e^{ui-(\log 2)i^2/2}$ converge uniformly, as $a\to\infty$, to
$\sum_{i\ge j}e^{ui-(\log 2)i^2/2}$, where $(a)_i$ is the falling factorial.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The finite falling-factorial correction and its effects are treated here. -/
public theorem finitePartition_tendstoUniformlyOn (j : ℕ) (M : ℝ) :
    TendstoUniformlyOn (fun a => finitePartition a j) (partition j) atTop (Iic M) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (pointwise_partition j M) ε hε] with a ha
  intro u hu
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (part_le a j u))]
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (part_le a j M))] at ha
  refine lt_of_le_of_lt ?_ ha
  apply hasSum_le _ ((hasSum_partition j u).sub (hasSum_finite a j u))
    ((hasSum_partition j M).sub (hasSum_finite a j M))
  intro r
  change w (j + r) u - cut a (j + r) * w (j + r) u ≤ _
  have hmono : w (j + r) u ≤ w (j + r) M := by unfold w; gcongr; exact hu
  nlinarith only [mul_nonneg (sub_nonneg.mpr (cut_mem a (j + r)).2) (sub_nonneg.mpr hmono)]

private noncomputable abbrev finiteObj (a j : ℕ) (T u : ℝ) := log (finitePartition a j u) - u * T

/-- **Prescribed-mean entropy for factorially corrected weights.** For nonnegative integers $a,j$
and a real number $T$, this is $J_{a,j}(T)=\inf_u(\log Z_{a,j}(u)-uT)$, where $Z_{a,j}(u)$ sums
$((a)_i/a^i)e^{ui-(\log 2)i^2/2}$ over $j\le i<a$. A logarithm at zero or an unbounded-below
infimum is assigned zero.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The formula above defines the version used here. -/
@[expose] public noncomputable def finiteEntropy (a j : ℕ) (T : ℝ) : ℝ :=
  ⨅ u : ℝ, log (finitePartition a j u) - u * T

private theorem lower_term (a j r : ℕ) (u : ℝ) :
    cut a (j + r) * w (j + r) u ≤ finitePartition a j u := by
  rw [← (hasSum_finite a j u).tsum_eq]
  exact (hasSum_finite a j u).summable.le_tsum r
    fun i _ => mul_nonneg (cut_mem _ _).1 (exp_pos _).le

private theorem lower_log {a j r : ℕ} (hr : 1 / 2 ≤ cut a (j + r)) (u : ℝ) :
    u * (j + r : ℕ) - c * ((j + r : ℕ) : ℝ) ^ 2 - log 2 ≤ log (finitePartition a j u) := by
  have hle := (mul_le_mul_of_nonneg_right hr (show 0 ≤ w (j + r) u from (exp_pos _).le)).trans
    (lower_term a j r u)
  have hl := log_le_log (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (exp_pos _)) hle
  rw [log_mul (by norm_num) (exp_pos _).ne', one_div, log_inv, log_exp] at hl
  linarith only [hl]

private noncomputable abbrev rad (j : ℕ) := 2 * (|log (partition j 0)| + 81 * c + log 2 + 1)

private theorem finite_min {j : ℕ} (hj : j ≤ 2) {a : ℕ} (h0 : 1 / 2 ≤ cut a j)
    (h7 : 1 / 2 ≤ cut a (j + 7)) {T : ℝ} (hT : T ∈ Icc (5 / 2 : ℝ) 5) :
    ∃ u ∈ Icc (-rad j) (rad j), finiteEntropy a j T = finiteObj a j T u ∧
      ∀ v, finiteObj a j T u ≤ finiteObj a j T v := by
  have hp : ∀ u, 0 < finitePartition a j u := fun u =>
    (mul_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) h0) (exp_pos _)).trans_le
      (lower_term a j 0 u)
  have hc : Continuous (finitePartition a j) := by unfold finitePartition; fun_prop
  have hct : Continuous (finiteObj a j T) := (hc.log (fun u => (hp u).ne')).sub
    (continuous_id.mul continuous_const)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hc0 : 0 < c := half_pos h2
  have hR : 0 < rad j := by unfold rad; positivity
  have hz : (0 : ℝ) ∈ Icc (-rad j) (rad j) := ⟨by linarith, hR.le⟩
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hz⟩ hct.continuousOn
  have hub (v : ℝ) : finiteObj a j T u ≤ finiteObj a j T v := by
    by_cases hv : v ∈ Icc (-rad j) (rad j)
    · exact hmin hv
    refine (hmin hz).trans ?_
    have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    have hlog := (log_le_log (hp 0) (part_le a j 0)).trans (le_abs_self _)
    unfold finiteObj
    rw [zero_mul, sub_zero]
    by_cases hv' : v < -rad j
    · have hlin := mul_nonneg (show 0 ≤ -v by linarith)
        (show 0 ≤ T - j - 1 / 2 by linarith [hT.1])
      have hcost : c * (j : ℝ) ^ 2 ≤ c * 2 ^ 2 := by gcongr
      have hl := lower_log (r := 0) h0 v
      simp only [Nat.add_zero] at hl
      unfold rad at hv'
      nlinarith only [hl, hlin, hcost, hv', hlog, hc0, h2]
    · have hvR : rad j < v := lt_of_not_ge fun hh => hv ⟨le_of_not_gt hv', hh⟩
      have hlin := mul_nonneg (show 0 ≤ v by linarith)
        (show 0 ≤ ((j + 7 : ℕ) : ℝ) - T - 1 by
          push_cast; linarith [hT.2, Nat.cast_nonneg (α := ℝ) j])
      have hcost : c * ((j + 7 : ℕ) : ℝ) ^ 2 ≤ c * 9 ^ 2 := by gcongr; push_cast; linarith
      have hl := lower_log h7 v
      unfold rad at hvR
      nlinarith only [hl, hlin, hcost, hvR, hlog, hc0, h2, abs_nonneg (log (partition j 0))]
  exact ⟨u, hu, le_antisymm (ciInf_le ⟨_, Set.forall_mem_range.mpr hub⟩ u) (le_ciInf hub), hub⟩

/-- **Uniform entropy limit on a mean interval.** Fix an integer $0\le j\le2$. As $a\to\infty$,
$J_{a,j}(T)$ converges uniformly to $J_j(T)$ on $5/2\le T\le5$. Both are infima over $u$ of
$\log Z(u)-uT$: in the finite sum the weights are $((a)_i/a^i)e^{ui-(\log 2)i^2/2}$ for
$j\le i<a$, and in the limit they are $e^{ui-(\log 2)i^2/2}$ for all $i\ge j$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The finite falling-factorial correction and its effects are treated here. -/
public theorem finiteEntropy_tendstoUniformlyOn {j : ℕ} (hj : j ≤ 2) :
    TendstoUniformlyOn (fun a => finiteEntropy a j) (entropy j) atTop (Icc (5 / 2 : ℝ) 5) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let b := (1 / 2 : ℝ) * w j (-rad j)
  have hb : 0 < b := mul_pos (by norm_num) (exp_pos _)
  have hconv := Metric.tendstoUniformlyOn_iff.mp (finitePartition_tendstoUniformlyOn j (rad j))
    (ε * b) (mul_pos hε hb)
  filter_upwards [hconv, (cut_tendsto j).eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1),
    (cut_tendsto (j + 7)).eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)] with a ha h0 h7
  intro T hT
  obtain ⟨u, hu, he, hmin⟩ := finite_min hj h0 h7 hT
  have hlower (v : ℝ) : (1 / 2) * w j v ≤ finitePartition a j v :=
    (mul_le_mul_of_nonneg_right h0 (exp_pos _).le).trans (lower_term a j 0 v)
  have hpos (v : ℝ) := (show 0 < (1 / 2 : ℝ) * w j v by positivity).trans_le (hlower v)
  have hl (v : ℝ) : finiteObj a j T u ≤ log (partition j v) - v * T :=
    (hmin v).trans (sub_le_sub_right (log_le_log (hpos v) (part_le a j v)) _)
  have hle : finiteObj a j T u ≤ entropy j T := le_ciInf hl
  have hupper : entropy j T ≤ log (partition j u) - u * T := ciInf_le
    (show BddBelow (range (fun v => log (partition j v) - v * T)) from
      ⟨_, forall_mem_range.mpr hl⟩) u
  have hb' : b ≤ finitePartition a j u := by
    refine le_trans ?_ (hlower u)
    dsimp [b, w]; gcongr; exact hu.1
  have heps := ha u hu.2
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (part_le a j u))] at heps
  have hdiff : partition j u / finitePartition a j u < 1 + ε :=
    (div_lt_iff₀ (hpos u)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hb' hε.le])
  have hlog := log_le_sub_one_of_pos (div_pos ((hpos u).trans_le (part_le a j u)) (hpos u))
  rw [log_div ((hpos u).trans_le (part_le a j u)).ne' (hpos u).ne'] at hlog
  rw [Real.dist_eq, he, abs_of_nonneg (sub_nonneg.mpr hle)]
  unfold finiteObj
  linarith only [hupper, hlog, hdiff]

/-- **Uniform confinement of the minimizing tilts.** For each integer $0\le j\le2$ there is a
constant $R>0$ such that for all sufficiently large $a$ and all $T\in[5/2,5]$, the objective
$\log Z_{a,j}(u)-uT$ attains its global infimum $J_{a,j}(T)$ at some $u\in[-R,R]$. Here
$Z_{a,j}(u)=\sum_{j\le i<a}((a)_i/a^i)e^{ui-(\log 2)i^2/2}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The finite falling-factorial correction and its effects are treated here. -/
public theorem finiteEntropy_minimizers {j : ℕ} (hj : j ≤ 2) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ a : ℕ in atTop, ∀ T ∈ Icc (5 / 2 : ℝ) 5,
      ∃ u ∈ Icc (-R) R, finiteEntropy a j T = log (finitePartition a j u) - u * T ∧
        ∀ v, log (finitePartition a j u) - u * T ≤ log (finitePartition a j v) - v * T := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨rad j, by unfold rad c; positivity, ?_⟩
  filter_upwards [(cut_tendsto j).eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1),
    (cut_tendsto (j + 7)).eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)] with a h0 h7
  exact fun _ hT => finite_min hj h0 h7 hT

/-- **Finite Gibbs probabilities for the class-size deficit.** For nonnegative integers $a,j$
and real $u$, the probability at $i$ is zero outside $j\le i<a$. Inside that interval it is
$((a)_i/a^i)e^{ui-(\log2)i^2/2}/Z_{a,j}(u)$, with $Z_{a,j}$ the sum of the numerators. If the
interval is empty all entries are zero.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The formula above defines the version used here. -/
@[expose] public noncomputable def finiteProbability (a j : ℕ) (u : ℝ) (i : ℕ) : ℝ :=
  if i ∈ Finset.Ico j a then (a.descFactorial i / (a : ℝ) ^ i) *
    exp (u * i - log 2 / 2 * (i : ℝ) ^ 2) / finitePartition a j u else 0

private theorem populated {a j : ℕ} (ha : j < a) (u : ℝ) : 0 < finitePartition a j u := by
  apply Finset.sum_pos _ ⟨j, Finset.mem_Ico.mpr ⟨le_rfl, ha⟩⟩
  intro i hi
  have hp : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hc : (0 : ℝ) < a.descFactorial i := by
    exact_mod_cast Nat.descFactorial_pos.mpr (Finset.mem_Ico.mp hi).2.le
  positivity

private theorem gibbs_stats {a j : ℕ} (ha : j < a) {T u : ℝ}
    (hmin : ∀ v, finiteObj a j T u ≤ finiteObj a j T v) :
    ∑ i ∈ Finset.Ico j a, finiteProbability a j u i = 1 ∧
      ∑ i ∈ Finset.Ico j a, (i : ℝ) * finiteProbability a j u i = T := by
  let W (i : ℕ) (v : ℝ) := corr a i * w i v
  let W' := ∑ i ∈ Finset.Ico j a, (i : ℝ) * W i u
  have hder (i : ℕ) : HasDerivAt (W i) (i * W i u) u := by
    have h := (((hasDerivAt_id u).mul_const (i : ℝ)).sub_const (c * (i : ℝ) ^ 2)).exp.const_mul
      (corr a i)
    convert! h using 1
    dsimp only [W, w, id_eq]; ring
  have hF : HasDerivAt (finitePartition a j) W' u :=
    HasDerivAt.fun_sum (fun i _ => hder i)
  have hobj : HasDerivAt (finiteObj a j T) (W' / finitePartition a j u - T) u := by
    convert! ((hF.log (populated ha u).ne').sub ((hasDerivAt_id u).mul_const T)) using 1
    simp
  have hcrit := (isMinOn_univ_iff.mpr hmin).isLocalMin Filter.univ_mem |>.hasDerivAt_eq_zero hobj
  constructor
  · calc
      _ = (∑ i ∈ Finset.Ico j a, W i u) / finitePartition a j u := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i hi => by simp only [finiteProbability,
          ite_eq_left hi, W, corr, w, c]
      _ = 1 := div_self (populated ha u).ne'
  · calc
      _ = W' / finitePartition a j u := by
        rw [show W' / finitePartition a j u = ∑ i ∈ Finset.Ico j a, ((i : ℝ) * W i u) /
          finitePartition a j u from Finset.sum_div ..]
        exact Finset.sum_congr rfl fun i hi => by
          simp only [finiteProbability, ite_eq_left hi, W, corr, w, c, mul_div_assoc]
      _ = _ := sub_eq_zero.mp hcrit

/-- **Finite Gibbs optimizer with a Gaussian tail.** For every integer $0\le j\le2$ there are
positive constants $R,D$ so that eventually in $a$, uniformly for $5/2\le T\le5$, some minimizing
$u\in[-R,R]$ yields probabilities $p_i$ on $j\le i<a$ with total one, mean $T$, and
$0\le p_i\le D e^{Ri-(\log2)i^2/2}$ for all such $i$. The probabilities are the normalized
factorially corrected Gaussian weights.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The finite falling-factorial correction and its effects are treated here. -/
public theorem finiteGibbs_optimizer {j : ℕ} (hj : j ≤ 2) : ∃ R D : ℝ, 0 < R ∧ 0 < D ∧
    ∀ᶠ a : ℕ in atTop, ∀ T ∈ Icc (5 / 2 : ℝ) 5, ∃ u ∈ Icc (-R) R,
      finiteEntropy a j T = log (finitePartition a j u) - u * T ∧
      (∑ i ∈ Finset.Ico j a, finiteProbability a j u i) = 1 ∧
      (∑ i ∈ Finset.Ico j a, (i : ℝ) * finiteProbability a j u i) = T ∧
      ∀ i ∈ Finset.Ico j a, 0 ≤ finiteProbability a j u i ∧ finiteProbability a j u i ≤
        D * exp (R * i - log 2 / 2 * (i : ℝ) ^ 2) := by
  obtain ⟨R, hR, hmin⟩ := finiteEntropy_minimizers hj
  let δ := (1 / 2 : ℝ) * w j (-R)
  have hδ : 0 < δ := mul_pos (by norm_num) (exp_pos _)
  refine ⟨R, δ⁻¹, hR, inv_pos.mpr hδ, ?_⟩
  filter_upwards [hmin, (cut_tendsto j).eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1),
    eventually_gt_atTop j] with a hm hhalf ha
  intro T hT
  obtain ⟨u, hu, he, hl⟩ := hm T hT
  obtain ⟨hs, hmu⟩ := gibbs_stats ha hl
  refine ⟨u, hu, he, hs, hmu, fun i hi => ?_⟩
  have hbase : δ ≤ finitePartition a j u := by
    refine le_trans ?_ (lower_term a j 0 u)
    change 1 / 2 * w j (-R) ≤ cut a j * w j u
    apply mul_le_mul hhalf _ (exp_pos _).le (cut_mem _ _).1
    dsimp only [w]; gcongr; exact hu.1
  rw [finiteProbability, ite_eq_left hi]
  have hh := (cut_mem a i).2
  rw [cut, ite_eq_left (Finset.mem_Ico.mp hi).2] at hh
  refine ⟨div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (exp_pos _).le)
    (populated ha u).le, ?_⟩
  rw [mul_comm δ⁻¹, ← div_eq_mul_inv]
  apply div_le_div₀ (exp_pos _).le _ hδ hbase
  calc
    _ ≤ 1 * w i R := mul_le_mul hh (by dsimp only [w]; gcongr; exact hu.2)
      (exp_pos _).le zero_le_one
    _ = _ := one_mul _

/-- **Lower bound on positive Gibbs probabilities.** For fixed $j\ge0$ and $R>0$ there is $C>0$
such that, for $j\le i<a$ and $|u|\le R$, the normalized factorially corrected probability
$p_i$ is positive and $-\log p_i\le C(a+1)^2$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The finite falling-factorial correction and its effects are treated here. -/
public theorem finiteProbability_log_lower (j : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ a i : ℕ, ∀ u ∈ Icc (-R) R, i ∈ Finset.Ico j a →
      0 < finiteProbability a j u i ∧ -log (finiteProbability a j u i) ≤ C * ((a : ℝ) + 1)^2 := by
  let M := |log (partition j R)|
  have hc : 0 < c := half_pos (log_pos (by norm_num))
  refine ⟨M + R + c + 2, by dsimp [M]; positivity, ?_⟩
  intro a i u hu hi
  have hia := (Finset.mem_Ico.mp hi).2
  have hja := (Finset.mem_Ico.mp hi).1.trans_lt hia
  have ha : 0 < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hi' : (i : ℝ) ≤ a := by exact_mod_cast hia.le
  have hp : 0 < (a.descFactorial i : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hia.le
  have h0 : 1 ≤ (a.descFactorial i : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hia.le
  have hpar : partition j u ≤ partition j R := hasSum_le (fun r => by
    apply exp_le_exp.mpr; gcongr; exact hu.2) (hasSum_partition j u) (hasSum_partition j R)
  have hlog := (log_le_log (populated hja u) ((part_le a j u).trans hpar)).trans (le_abs_self _)
  rw [finiteProbability, ite_eq_left hi]
  refine ⟨by positivity [populated hja u], ?_⟩
  rw [log_div (by positivity) (populated hja u).ne', log_mul (by positivity) (exp_pos _).ne',
    log_div hp.ne' (pow_pos ha _).ne', log_pow, log_exp]
  have hsq : (1 : ℝ) ≤ ((a : ℝ) + 1)^2 := by nlinarith [sq_nonneg (a : ℝ)]
  have ha2 : (a : ℝ) ≤ ((a : ℝ) + 1)^2 := by nlinarith [sq_nonneg (a : ℝ)]
  have hi2 : (i : ℝ)^2 ≤ ((a : ℝ) + 1)^2 := by gcongr; linarith
  have hprod : (i : ℝ) * log a ≤ ((a : ℝ) + 1)^2 := calc
    _ ≤ (a : ℝ) * a := mul_le_mul hi' (by linarith [log_le_sub_one_of_pos ha])
      (log_natCast_nonneg _) ha.le
    _ ≤ _ := by nlinarith
  change -(log (a.descFactorial i) - i * log a + (u * i - c * (i : ℝ)^2) -
    log (finitePartition a j u)) ≤ (M + R + c + 2) * _
  change _ ≤ M at hlog
  nlinarith only [hlog, log_nonneg h0, hprod, hsq, mul_le_mul_of_nonneg_left hi2 hc.le,
    mul_le_mul_of_nonneg_left hsq (show 0 ≤ M from abs_nonneg _),
    mul_le_mul_of_nonneg_left (hi'.trans ha2) hR.le,
    mul_le_mul_of_nonneg_right hu.1 (Nat.cast_nonneg i)]

end DiscreteGaussian
