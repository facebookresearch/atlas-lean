/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.ClassificationCalibration
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# For γ ≥ 2 and 1/2 < p < 1, focal-loss minimizers exist and lie in (1/2, p)

A binary label is $1$ with probability $p$, and a model reports the probability $q \in (0, 1)$.
For an exponent $\gamma \ge 0$, the focal loss of the report is
$$
\mathrm{FL}_\gamma(p, q) = -p (1 - q)^\gamma \log q - (1 - p) q^\gamma \log (1 - q);
$$
for $\gamma = 0$ it is the cross-entropy, whose minimizers on $(0, 1)$ all equal $p$ (tests).
For the logistic function $\sigma$, the margin loss
$\varphi_\gamma(\alpha) = -(1 - \sigma(\alpha))^\gamma \log \sigma(\alpha)$ is the focal loss of the
report $\sigma(\alpha)$ when the label is $1$, and

$$\mathrm{FL}_\gamma(p, \sigma(\alpha)) = p\, \varphi_\gamma(\alpha) + (1 - p)\,
\varphi_\gamma(-\alpha).$$

* `focalLoss`, `focalMargin`: the focal loss of a report and of a margin.
* `focalRecovery`: the map $\psi_\gamma$ that sends a minimizer back to the probability $p$.
* `focalLoss_minimizers`: for $\gamma \ge 2$ and $1/2 < p < 1$, the focal loss has a minimizer on
  $(0, 1)$, and every minimizer $q$ satisfies $1/2 < q < p$: the report $p$ is never a minimizer.
* `isClassificationCalibrated_focalMargin`: for every $\gamma \ge 0$, the margin loss
  $\varphi_\gamma$ is classification-calibrated.
* `eq_focalRecovery_of_isMinOn`: for every $\gamma \ge 0$ and every real $p$, every minimizer $q$ of
  the focal loss on $(0, 1)$ gives back $p = \psi_\gamma(q)$.

**Reading.** For $\gamma \ge 2$ and a label of probability $1/2 < p < 1$, a report that minimizes
the focal loss lies strictly between $1/2$ and $p$: on the side of the more likely label, and
under-confident. For $\gamma = 2$ and $p = 9/10$, the report $9/10$ has a focal loss more than twice
that of the report $7/10$ (tests). The map $\psi_\gamma$ recovers $p$ from a minimizer.

## References

* T.-Y. Lin, P. Goyal, R. Girshick, K. He and P. Dollár, *Focal Loss for Dense Object Detection*,
  IEEE International Conference on Computer Vision (ICCV), 2017.
* N. Charoenphakdee, J. Vongkulbhisal, N. Chairatanakul and M. Sugiyama, *On Focal Loss for
  Class-Posterior Probability Estimation: A Theoretical Perspective*, IEEE/CVF Conference on
  Computer Vision and Pattern Recognition (CVPR), 2021.
* P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, *Convexity, Classification, and Risk Bounds*,
  Journal of the American Statistical Association 101 (2006).
-/

@[expose] public section

namespace Cslib.MachineLearning.FocalLoss

open Filter Topology Set Cslib.MachineLearning.ClassificationCalibration

/-- **The focal loss of a report.** For an exponent $\gamma$, a weight $p$ of the label $1$ and a
report $q$, $$ \mathrm{FL}_\gamma(p, q) = -p (1 - q)^\gamma \log q - (1 - p) q^\gamma \log (1 - q),
$$ with real powers. For $0 \le p \le 1$ and $q \in (0, 1)$ it is the expected focal loss of the
report $q$ when the label is $1$ with probability $p$; the formula is defined for all reals, with
Lean's conventions outside $(0, 1)$: $\log x = \log |x|$ with $\log 0 = 0$, $0^\gamma = 0$ for
$\gamma \ne 0$, $0^0 = 1$, and $x^\gamma = |x|^\gamma \cos(\pi \gamma)$ for $x < 0$. For
$\gamma = 0$ it is the cross-entropy.

Source: T.-Y. Lin, P. Goyal, R. Girshick, K. He and P. Dollár, *Focal Loss for Dense Object
Detection*, IEEE International Conference on Computer Vision (ICCV), 2017. -/
noncomputable def focalLoss (γ p q : ℝ) : ℝ :=
  -p * (1 - q) ^ γ * Real.log q - (1 - p) * q ^ γ * Real.log (1 - q)

/-- **The focal loss of a margin.** For an exponent $\gamma$ and a margin $\alpha$, the loss
$\varphi_\gamma(\alpha) = -(1 - \sigma(\alpha))^\gamma \log \sigma(\alpha)$, where
$\sigma(\alpha) = 1/(1 + e^{-\alpha})$ is the logistic function: the focal loss of the report
$\sigma(\alpha)$ when the label is $1$.

Source: the focal loss on the logistic output, T.-Y. Lin, P. Goyal, R. Girshick, K. He and P.
Dollár, *Focal Loss for Dense Object Detection*, IEEE International Conference on Computer Vision
(ICCV), 2017; as a margin loss, introduced here, as notation. -/
noncomputable def focalMargin (γ α : ℝ) : ℝ :=
  -(1 - Real.sigmoid α) ^ γ * Real.log (Real.sigmoid α)

/-- **The recovery map of the focal loss.** For an exponent $\gamma$ and a report $q$, let
$s(x) = (1 - x)^\gamma / x - \gamma (1 - x)^{\gamma - 1} \log x$; then
$\psi_\gamma(q) = s(1 - q) / (s(1 - q) + s(q))$, which is $0$ when the denominator is $0$, by the
convention $a / 0 = 0$.

Source: N. Charoenphakdee, J. Vongkulbhisal, N. Chairatanakul and M. Sugiyama, *On Focal Loss for
Class-Posterior Probability Estimation: A Theoretical Perspective*, IEEE/CVF Conference on Computer
Vision and Pattern Recognition (CVPR), 2021, in substance; written here with the function $s$. -/
noncomputable def focalRecovery (γ q : ℝ) : ℝ :=
  (q ^ γ / (1 - q) - γ * q ^ (γ - 1) * Real.log (1 - q)) /
    ((q ^ γ / (1 - q) - γ * q ^ (γ - 1) * Real.log (1 - q)) +
      ((1 - q) ^ γ / q - γ * (1 - q) ^ (γ - 1) * Real.log q))

-- The loss of a report when the label is `1`: `A(q) = -(1 - q)^γ log q`.
private noncomputable def lossOne (γ q : ℝ) : ℝ := -(1 - q) ^ γ * Real.log q

-- Minus the slope of `A`: `s(q) = (1 - q)^γ / q - γ (1 - q)^(γ - 1) log q`.
private noncomputable def slope (γ q : ℝ) : ℝ :=
  (1 - q) ^ γ / q - γ * (1 - q) ^ (γ - 1) * Real.log q

-- The focal loss is `p A(q) + (1 - p) A(1 - q)`.
private theorem focalLoss_eq (γ p q : ℝ) :
    focalLoss γ p q = p * lossOne γ q + (1 - p) * lossOne γ (1 - q) := by
  simp only [focalLoss, lossOne, sub_sub_cancel]
  ring

-- The focal loss is symmetric in `(p, q) ↦ (1 - p, 1 - q)`.
private theorem focalLoss_one_sub (γ p q : ℝ) :
    focalLoss γ (1 - p) (1 - q) = focalLoss γ p q := by
  rw [focalLoss_eq, focalLoss_eq, sub_sub_cancel, sub_sub_cancel]
  ring

-- The recovery map in terms of `s`.
private theorem focalRecovery_eq (γ q : ℝ) :
    focalRecovery γ q = slope γ (1 - q) / (slope γ (1 - q) + slope γ q) := by
  simp only [focalRecovery, slope, sub_sub_cancel]

-- The slope of `A` at `q ∈ (0, 1)` is `-s(q)`.
private theorem hasDerivAt_lossOne (γ : ℝ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (lossOne γ) (-slope γ q) q := by
  have h1 : (1 - q) ≠ 0 := by linarith [hq.2]
  have hpow : HasDerivAt (fun x => (1 - x) ^ γ) (γ * (1 - q) ^ (γ - 1) * (-1)) q := by
    have := ((hasDerivAt_id q).const_sub 1).rpow_const (p := γ) (Or.inl h1)
    simp only [id] at this
    convert this using 1
    ring
  have hlog : HasDerivAt Real.log q⁻¹ q := Real.hasDerivAt_log hq.1.ne'
  have := (hpow.mul hlog).neg
  convert this using 1
  · ext x; simp [lossOne]
  · simp only [slope]; field_simp; ring

-- `s(q) > 0` on `(0, 1)` for `γ ≥ 0`.
private theorem slope_pos {γ q : ℝ} (hγ : 0 ≤ γ) (hq : q ∈ Ioo (0 : ℝ) 1) : 0 < slope γ q := by
  have h1 : 0 < 1 - q := by linarith [hq.2]
  have hlog : Real.log q < 0 := Real.log_neg hq.1 hq.2
  have ha : 0 < (1 - q) ^ γ / q := div_pos (Real.rpow_pos_of_pos h1 _) hq.1
  have hb : 0 ≤ γ * (1 - q) ^ (γ - 1) := mul_nonneg hγ (Real.rpow_nonneg h1.le _)
  simp only [slope]
  nlinarith

-- The slope of the focal loss at `q ∈ (0, 1)`.
private theorem hasDerivAt_focalLoss (γ p : ℝ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (focalLoss γ p) (-p * slope γ q + (1 - p) * slope γ (1 - q)) q := by
  have hq' : 1 - q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have h2 : HasDerivAt (fun x => lossOne γ (1 - x)) (slope γ (1 - q)) q := by
    have := HasDerivAt.comp q (hasDerivAt_lossOne γ hq') ((hasDerivAt_id q).const_sub 1)
    convert this using 1
    · rfl
    · ring
  have := ((hasDerivAt_lossOne γ hq).const_mul p).add (h2.const_mul (1 - p))
  convert this using 1
  · ext x; exact focalLoss_eq γ p x
  · ring

-- The focal loss is continuous on `(0, 1)`.
private theorem continuousOn_focalLoss (γ p : ℝ) : ContinuousOn (focalLoss γ p) (Ioo 0 1) :=
  fun _ hq => (hasDerivAt_focalLoss γ p hq).continuousAt.continuousWithinAt

-- `A` is strictly decreasing on `(0, 1)` for `γ ≥ 0`.
private theorem strictAntiOn_lossOne {γ : ℝ} (hγ : 0 ≤ γ) : StrictAntiOn (lossOne γ) (Ioo 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun _ hq => (hasDerivAt_lossOne γ hq).continuousAt.continuousWithinAt)
    (fun q hq => by
      rw [interior_Ioo] at hq
      rw [(hasDerivAt_lossOne γ hq).deriv]
      exact neg_neg_of_pos (slope_pos hγ hq))

-- `A(q) → ∞` as `q → 0⁺`.
private theorem tendsto_lossOne (γ : ℝ) : Tendsto (lossOne γ) (𝓝[>] 0) atTop := by
  have hc : Tendsto (fun q : ℝ => (1 - q) ^ γ) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun q : ℝ => (1 - q) ^ γ) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun q => -Real.log q) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have := hc.pos_mul_atTop one_pos hl
  refine this.congr fun q => ?_
  simp [lossOne]

-- For `0 < p ≤ 1`, the focal loss tends to `∞` as `q → 0⁺`.
private theorem tendsto_focalLoss_zero (γ : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Tendsto (focalLoss γ p) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_lossOne γ).const_mul_atTop hp0)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
  rw [focalLoss_eq]
  have h1 : 0 < 1 - q := by linarith [hq.2]
  have : 0 ≤ lossOne γ (1 - q) := by
    have hlog : Real.log (1 - q) ≤ 0 := Real.log_nonpos h1.le (by linarith [hq.1])
    have := Real.rpow_nonneg hq.1.le γ
    simp only [lossOne, sub_sub_cancel]
    nlinarith
  nlinarith

-- For `0 ≤ p < 1`, the focal loss tends to `∞` as `q → 1⁻`.
private theorem tendsto_focalLoss_one (γ : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Tendsto (focalLoss γ p) (𝓝[<] 1) atTop := by
  have hmap : Tendsto (fun q : ℝ => 1 - q) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun q : ℝ => 1 - q) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact sub_pos.2 hq
  have := (tendsto_focalLoss_zero γ (p := 1 - p) (by linarith) (by linarith)).comp hmap
  refine this.congr fun q => ?_
  simp only [Function.comp_apply]
  rw [focalLoss_one_sub]

-- For `0 < b < 1`, a function continuous on `(0, 1)` that tends to `∞` at `0⁺` has a minimizer on
-- `(0, b]`.
private theorem exists_isMinOn_Ioc {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1))
    (h0 : Tendsto f (𝓝[>] 0) atTop) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ q ∈ Ioc 0 b, IsMinOn f (Ioc 0 b) q := by
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h0.eventually_gt_atTop (f b))
  set c := min (δ / 2) b with hc
  have hc0 : 0 < c := lt_min (by linarith [hδ.out]) hb0
  have hcb : c ≤ b := min_le_right _ _
  have hcδ : c < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith [hδ.out])
  have hsub : Icc c b ⊆ Ioo 0 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨q, hq, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hcb) (hf.mono hsub)
  refine ⟨q, ⟨by linarith [hq.1], hq.2⟩, fun x hx => ?_⟩
  by_cases hxc : c ≤ x
  · exact hmin ⟨hxc, hx.2⟩
  · have hfx : f b < f x := hδs ⟨hx.1, by linarith⟩
    have hfq : f q ≤ f b := hmin ⟨hcb, le_rfl⟩
    exact (hfq.trans hfx.le)

-- A function continuous on `(0, 1)` that tends to `∞` at both ends has a minimizer on `(0, 1)`.
private theorem exists_isMinOn_Ioo {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1))
    (h0 : Tendsto f (𝓝[>] 0) atTop) (h1 : Tendsto f (𝓝[<] 1) atTop) :
    ∃ q ∈ Ioo 0 1, IsMinOn f (Ioo 0 1) q := by
  obtain ⟨δ, hδ, hδs⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (h0.eventually_gt_atTop (f (1 / 2)))
  obtain ⟨ε, hε, hεs⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1 (h1.eventually_gt_atTop (f (1 / 2)))
  set c := min (δ / 2) (1 / 2) with hc
  set d := max ((ε + 1) / 2) (1 / 2) with hd
  have hc0 : 0 < c := lt_min (by linarith [hδ.out]) (by norm_num)
  have hch : c ≤ 1 / 2 := min_le_right _ _
  have hcδ : c < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith [hδ.out])
  have hεl : ε < 1 := hε.out
  have hd1 : d < 1 := max_lt (by linarith) (by norm_num)
  have hdh : 1 / 2 ≤ d := le_max_right _ _
  have hdε : ε < d := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsub : Icc c d ⊆ Ioo 0 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨q, hq, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (hch.trans hdh)) (hf.mono hsub)
  have hfq : f q ≤ f (1 / 2) := hmin ⟨hch, hdh⟩
  refine ⟨q, hsub hq, fun x hx => ?_⟩
  by_cases hxc : c ≤ x
  · by_cases hxd : x ≤ d
    · exact hmin ⟨hxc, hxd⟩
    · exact hfq.trans (hεs ⟨by linarith, hx.2⟩).le
  · exact hfq.trans (hδs ⟨hx.1, by linarith⟩).le

-- An interior minimizer has slope zero: `p s(q) = (1 - p) s(1 - q)`.
private theorem slope_eq_of_isMinOn {γ p q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hmin : IsMinOn (focalLoss γ p) (Ioo 0 1) q) :
    -p * slope γ q + (1 - p) * slope γ (1 - q) = 0 :=
  (hmin.isLocalMin (Ioo_mem_nhds hq.1 hq.2)).hasDerivAt_eq_zero (hasDerivAt_focalLoss γ p hq)

-- For `γ ≥ 0` and `p > 1/2`, every minimizer on `(0, 1)` exceeds `1/2`.
private theorem half_lt_of_isMinOn {γ p q : ℝ} (hγ : 0 ≤ γ) (hp : 1 / 2 < p)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hmin : IsMinOn (focalLoss γ p) (Ioo 0 1) q) : 1 / 2 < q := by
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · -- the report `1 - q` does strictly better
    have hq' : 1 - q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have hA : lossOne γ (1 - q) < lossOne γ q := strictAntiOn_lossOne hγ hq hq' (by linarith)
    have h := isMinOn_iff.1 hmin _ hq'
    rw [focalLoss_eq, focalLoss_eq, sub_sub_cancel] at h
    nlinarith
  · -- the slope at `1/2` is `(1 - 2p) s(1/2) ≠ 0`
    have h := slope_eq_of_isMinOn hq hmin
    rw [heq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    have := slope_pos hγ (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
    nlinarith

/-- **For $\gamma \ge 2$ and a label of probability $1/2 < p < 1$, the focal loss has a minimizer on
$(0, 1)$, and every minimizer $q$ satisfies $1/2 < q < p$.** Let $\gamma \ge 2$ and $1/2 < p < 1$.
Then the function $q \mapsto \mathrm{FL}_\gamma(p, q)$ attains its least value on $(0, 1)$, and
every $q \in (0, 1)$ where it does satisfies $1/2 < q < p$. In particular the report $q = p$ is not
a minimizer.

Source: that the minimizer differs from $p$ (the focal loss is not strictly proper) and lies on the
side of $1/2$ where $p$ is (classification calibration) is shown in substance by N. Charoenphakdee,
J. Vongkulbhisal, N. Chairatanakul and M. Sugiyama, *On Focal Loss for Class-Posterior Probability
Estimation: A Theoretical Perspective*, IEEE/CVF Conference on Computer Vision and Pattern
Recognition (CVPR), 2021. Derived here: the existence of a minimizer and its location in $(1/2, p)$
for $\gamma \ge 2$, with their proofs. -/
theorem focalLoss_minimizers {γ p : ℝ} (hγ : 2 ≤ γ) (hp : 1 / 2 < p) (hp1 : p < 1) :
    (∃ q ∈ Ioo (0 : ℝ) 1, IsMinOn (focalLoss γ p) (Ioo 0 1) q) ∧
    ∀ q ∈ Ioo (0 : ℝ) 1, IsMinOn (focalLoss γ p) (Ioo 0 1) q → 1 / 2 < q ∧ q < p := by
  have hγ0 : 0 ≤ γ := by linarith
  refine ⟨exists_isMinOn_Ioo (continuousOn_focalLoss γ p)
    (tendsto_focalLoss_zero γ (by linarith) hp1.le) (tendsto_focalLoss_one γ (by linarith) hp1),
    fun q hq hmin => ?_⟩
  have hhalf := half_lt_of_isMinOn hγ0 hp hq hmin
  refine ⟨hhalf, ?_⟩
  by_contra hpq
  push Not at hpq
  have hcrit := slope_eq_of_isMinOn hq hmin
  set u := 1 - q with hu
  have hu0 : 0 < u := by linarith [hq.2]
  have huq : u < q := by linarith
  have hq' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, by linarith [hq.1]⟩
  have hsq := slope_pos hγ0 hq
  have hsu := slope_pos hγ0 hq'
  -- the slope at `q` for the probability `q` is positive
  have hD : 0 < -q * slope γ q + (1 - q) * slope γ u := by
    have hlq : Real.log q < 0 := Real.log_neg hq.1 hq.2
    have hlu : Real.log u < Real.log q := Real.log_lt_log hu0 huq
    have hpowγ : u ^ γ < q ^ γ := Real.rpow_lt_rpow hu0.le huq (by linarith)
    have hpow2 : u ^ (γ - 2) ≤ q ^ (γ - 2) := Real.rpow_le_rpow hu0.le huq.le (by linarith)
    have equ : u ^ (γ - 1) = u * u ^ (γ - 2) := by
      rw [show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add_one hu0.ne', mul_comm]
    have eqq : q ^ (γ - 1) = q * q ^ (γ - 2) := by
      rw [show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add_one hq.1.ne', mul_comm]
    have eu : u ^ γ = u * u ^ (γ - 1) := by
      rw [show γ = (γ - 1) + 1 by ring, Real.rpow_add_one hu0.ne', mul_comm]; ring_nf
    have eq' : q ^ γ = q * q ^ (γ - 1) := by
      rw [show γ = (γ - 1) + 1 by ring, Real.rpow_add_one hq.1.ne', mul_comm]; ring_nf
    have hexp : -q * slope γ q + (1 - q) * slope γ u =
        (q ^ γ - u ^ γ) + γ * (u * q * (q ^ (γ - 2) * (-Real.log u) -
          u ^ (γ - 2) * (-Real.log q))) := by
      simp only [slope]
      rw [show (1 : ℝ) - u = q by rw [hu]; ring, show (1 : ℝ) - q = u from hu.symm, equ, eqq]
      field_simp
      ring
    have hbr : 0 ≤ q ^ (γ - 2) * (-Real.log u) - u ^ (γ - 2) * (-Real.log q) := by
      have h0 : 0 ≤ u ^ (γ - 2) := Real.rpow_nonneg hu0.le _
      nlinarith
    rw [hexp]
    have : 0 ≤ γ * (u * q * (q ^ (γ - 2) * (-Real.log u) - u ^ (γ - 2) * (-Real.log q))) :=
      mul_nonneg hγ0 (mul_nonneg (mul_nonneg hu0.le hq.1.le) hbr)
    linarith
  -- moving the probability from `p` up to `q` lowers the slope
  have : -q * slope γ q + (1 - q) * slope γ u ≤ -p * slope γ q + (1 - p) * slope γ u := by
    nlinarith
  linarith

-- The conditional risk of the margin loss is the focal loss of the report `σ(α)`.
private theorem condRisk_focalMargin (γ η α : ℝ) :
    condRisk (focalMargin γ) η α = focalLoss γ η (Real.sigmoid α) := by
  simp only [condRisk, focalMargin, focalLoss, Real.sigmoid_neg, sub_sub_cancel]
  ring

-- The margin loss is nonnegative.
private theorem focalMargin_nonneg (γ α : ℝ) : 0 ≤ focalMargin γ α := by
  have h0 := Real.sigmoid_pos α
  have h1 := Real.sigmoid_lt_one α
  have hlog : Real.log (Real.sigmoid α) ≤ 0 := Real.log_nonpos h0.le h1.le
  have := Real.rpow_nonneg (show 0 ≤ 1 - Real.sigmoid α by linarith) γ
  simp only [focalMargin]
  nlinarith

-- A margin `α ≤ 0` gives a report in `(0, 1/2]`.
private theorem sigmoid_mem_Ioc {α : ℝ} (hα : α ≤ 0) : Real.sigmoid α ∈ Ioc (0 : ℝ) (1 / 2) := by
  have := Real.sigmoid_le hα
  rw [Real.sigmoid_zero] at this
  exact ⟨Real.sigmoid_pos α, by linarith⟩

-- The case `1/2 < η ≤ 1` of classification calibration.
private theorem optRisk_lt_wrongSignRisk {γ η : ℝ} (hγ : 0 ≤ γ) (hη : 1 / 2 < η) (hη1 : η ≤ 1) :
    optRisk (focalMargin γ) η < wrongSignRisk (focalMargin γ) η := by
  have hbdd : BddBelow (range (condRisk (focalMargin γ) η)) :=
    ⟨0, by
      rintro _ ⟨α, rfl⟩
      exact condRisk_nonneg (focalMargin_nonneg γ) ⟨by linarith, hη1⟩ α⟩
  -- a report `q` and a lower bound `L` of the risks of the wrong sign with `FL(q) < L`
  suffices h : ∃ q ∈ Ioo (0 : ℝ) 1, ∃ L, focalLoss γ η q < L ∧
      ∀ α ≤ 0, L ≤ focalLoss γ η (Real.sigmoid α) by
    obtain ⟨q, hq, L, hlt, hL⟩ := h
    obtain ⟨α₀, hα₀⟩ : q ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact hq
    have h1 : optRisk (focalMargin γ) η ≤ focalLoss γ η q := by
      rw [← hα₀, ← condRisk_focalMargin]
      exact ciInf_le hbdd α₀
    have h2 : L ≤ wrongSignRisk (focalMargin γ) η := by
      have : Nonempty {α : ℝ // α * (2 * η - 1) ≤ 0} := ⟨⟨0, by simp⟩⟩
      refine le_ciInf fun α => ?_
      rw [condRisk_focalMargin]
      apply hL
      have := α.2
      nlinarith
    linarith
  rcases hη1.lt_or_eq with hlt1 | heq1
  · obtain ⟨q, hq, hmin⟩ := exists_isMinOn_Ioo (continuousOn_focalLoss γ η)
      (tendsto_focalLoss_zero γ (by linarith) hη1) (tendsto_focalLoss_one γ (by linarith) hlt1)
    obtain ⟨q₁, hq₁, hmin₁⟩ := exists_isMinOn_Ioc (continuousOn_focalLoss γ η)
      (tendsto_focalLoss_zero γ (by linarith) hη1) (b := 1 / 2) (by norm_num) (by norm_num)
    refine ⟨q, hq, focalLoss γ η q₁, ?_, fun α hα => isMinOn_iff.1 hmin₁ _ (sigmoid_mem_Ioc hα)⟩
    by_contra hge
    push Not at hge
    -- otherwise `q₁ ≤ 1/2` would minimize on `(0, 1)`
    have hq₁' : q₁ ∈ Ioo (0 : ℝ) 1 := ⟨hq₁.1, by linarith [hq₁.2]⟩
    have hmin' : IsMinOn (focalLoss γ η) (Ioo 0 1) q₁ :=
      isMinOn_iff.2 fun x hx => hge.trans (isMinOn_iff.1 hmin x hx)
    have := half_lt_of_isMinOn hγ hη hq₁' hmin'
    linarith [hq₁.2]
  · subst heq1
    have hone : ∀ x, focalLoss γ 1 x = lossOne γ x := fun x => by rw [focalLoss_eq]; ring
    have hanti := strictAntiOn_lossOne hγ
    refine ⟨3 / 4, by norm_num, lossOne γ (1 / 2), ?_, fun α hα => ?_⟩
    · rw [hone]
      exact hanti (by norm_num) (by norm_num) (by norm_num)
    · rw [hone]
      have hm := sigmoid_mem_Ioc hα
      exact hanti.antitoneOn ⟨hm.1, by linarith [hm.2]⟩ (by norm_num) hm.2

/-- **For every $\gamma \ge 0$, the focal margin loss is classification-calibrated.** Let
$\gamma \ge 0$ and $\varphi_\gamma(\alpha) = -(1 - \sigma(\alpha))^\gamma \log \sigma(\alpha)$. For
every $\eta \in [0, 1]$ with $\eta \ne 1/2$, the least conditional risk
$\inf_\alpha (\eta \varphi_\gamma(\alpha) + (1 - \eta) \varphi_\gamma(-\alpha))$ is strictly smaller
than the least conditional risk over the margins $\alpha$ with $\alpha (2\eta - 1) \le 0$, the
margins of the wrong sign.

Source: N. Charoenphakdee, J. Vongkulbhisal, N. Chairatanakul and M. Sugiyama, *On Focal Loss for
Class-Posterior Probability Estimation: A Theoretical Perspective*, IEEE/CVF Conference on Computer
Vision and Pattern Recognition (CVPR), 2021, in substance, for the definition of P. L. Bartlett, M.
I. Jordan and J. D. McAuliffe, *Convexity, Classification, and Risk Bounds*, Journal of the American
Statistical Association 101 (2006); derived here, with its proof. -/
theorem isClassificationCalibrated_focalMargin {γ : ℝ} (hγ : 0 ≤ γ) :
    IsClassificationCalibrated (focalMargin γ) := by
  intro η hη hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := optRisk_lt_wrongSignRisk hγ (η := 1 - η) (by linarith) (by linarith [hη.1])
    rwa [optRisk_one_sub, wrongSignRisk_one_sub] at h
  · exact optRisk_lt_wrongSignRisk hγ hgt hη.2

/-- **For every $\gamma \ge 0$ and every real $p$, every minimizer $q$ of the focal loss on $(0, 1)$
gives back $p = \psi_\gamma(q)$.** Let $\gamma \ge 0$, $p$ real and $q \in (0, 1)$ a point where
$x \mapsto \mathrm{FL}_\gamma(p, x)$ attains its least value on $(0, 1)$. Then $p = \psi_\gamma(q)$.
For $\gamma = 0$, $\psi_0(q) = q$ (tests).

Source: N. Charoenphakdee, J. Vongkulbhisal, N. Chairatanakul and M. Sugiyama, *On Focal Loss for
Class-Posterior Probability Estimation: A Theoretical Perspective*, IEEE/CVF Conference on Computer
Vision and Pattern Recognition (CVPR), 2021, in substance; derived here, with its proof. -/
theorem eq_focalRecovery_of_isMinOn {γ p q : ℝ} (hγ : 0 ≤ γ) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hmin : IsMinOn (focalLoss γ p) (Ioo 0 1) q) : p = focalRecovery γ q := by
  have hq' : 1 - q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have h := slope_eq_of_isMinOn hq hmin
  have hs := slope_pos hγ hq
  have hs' := slope_pos hγ hq'
  rw [focalRecovery_eq, eq_div_iff (by linarith)]
  linarith

end Cslib.MachineLearning.FocalLoss
