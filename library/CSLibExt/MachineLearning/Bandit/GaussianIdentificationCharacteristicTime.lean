/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.IdentificationCharacteristicTime
public import MathlibExt.InformationTheory.ScalarGaussianKL

/-! # The identification characteristic time for two unit-variance Gaussian arms -/

public section

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal Topology

namespace Cslib.MachineLearning.Bandit

/-- Two distinct means for two Gaussian arms, in arm order.
The two variances are fixed to one in the Gaussian experiment; equal means are excluded.

Source: E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in
Multi-Armed Bandit Models*, JMLR 17 (2016), 1–42, Theorem 6 and equations (8)–(9), p. 11,
[publisher PDF](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf). -/
abbrev GaussianMeanPair := {m : ℝ × ℝ // m.1 ≠ m.2}

/-- The larger-mean arm of a separated pair, indexed from zero.
This is the unique best arm of the corresponding Gaussian instance.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 2.1, p. 3 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
noncomputable def GaussianMeanPair.winner (m : GaussianMeanPair) : Fin 2 :=
  if m.val.2 < m.val.1 then 0 else 1

/-- **Unit Gaussian pair characteristic time.** This is the reciprocal information rate whose
alternatives are all pairs of distinct real means with the opposite best arm; both variances
are one, and the reward divergences point from the specified pair to the alternative.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
equation (1), p. 4 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
noncomputable def GaussianMeanPair.characteristicTime (m : GaussianMeanPair) : ℝ≥0∞ :=
  identificationCharacteristicTime GaussianMeanPair.winner (fun u v a ↦
    InformationTheory.klDiv (gaussianReal (![u.val.1,u.val.2] a) 1)
      (gaussianReal (![v.val.1,v.val.2] a) 1)) m

/-- **Sample scale for two equal-variance Gaussian arms.** Suppose the first arm has larger mean
than the second, both rewards have variance one, and the mean gap is $\Delta$. The identification
characteristic time for the class of pairs with distinct real means is $8/\Delta^2$.

Source: E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in
Multi-Armed Bandit Models*, JMLR 17 (2016), 1–42, Theorem 6 and equations (8)–(9), p. 11,
[publisher PDF](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf). The paper gives the
value for an infimum of armwise maxima, not a supremum over allocations.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
equation (1) (PDF p. 4) and Section 2.2, two-arm and Gaussian cases (PDF p. 6).
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
theorem GaussianMeanPair.characteristicTime_eq (m : GaussianMeanPair) (hm : m.val.2 < m.val.1) :
    m.characteristicTime = ENNReal.ofReal (8/(m.val.1-m.val.2)^2) := by
  classical
  let Δ := m.val.1-m.val.2
  let mid := (m.val.1+m.val.2)/2
  let Alt := {l : GaussianMeanPair // l.winner ≠ m.winner}
  let J (w : PMF (Fin 2)) (l : GaussianMeanPair) : ℝ≥0∞ :=
    w 0 * ENNReal.ofReal ((m.val.1-l.val.1)^2/2) + w 1 * ENNReal.ofReal ((m.val.2-l.val.2)^2/2)
  have hrew : m.characteristicTime = (⨆ w : PMF (Fin 2), ⨅ l : Alt, J w l.val)⁻¹ := by
    unfold GaussianMeanPair.characteristicTime identificationCharacteristicTime
    simp [J, Fin.sum_univ_two,
      MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal_same_variance, Alt]
  have hsum (w : PMF (Fin 2)) : w 0 + w 1 = 1 := by
    simpa only [tsum_fintype, Fin.sum_univ_two] using w.tsum_coe
  have hupper (w : PMF (Fin 2)) : (⨅ l : Alt, J w l.val) ≤ ENNReal.ofReal (Δ^2/8) := by
    have lim : Tendsto (fun e : ℝ ↦ ENNReal.ofReal ((Δ/2+e)^2/2)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (Δ^2/8))) := by
      have hc : Continuous (fun e : ℝ ↦ ENNReal.ofReal ((Δ/2+e)^2/2)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop : Continuous (fun e : ℝ ↦ (Δ/2+e)^2/2))
      have hzero : (Δ/2+(0 : ℝ))^2/2 = Δ^2/8 := by ring
      simpa only [hzero] using hc.continuousWithinAt.tendsto (x := 0) (s := Set.Ioi 0)
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with e he
    have he' : 0 < e := he
    let l : GaussianMeanPair := ⟨(mid-e,mid+e), by dsimp; linarith⟩
    have hal : l.winner ≠ m.winner := by
      simp [GaussianMeanPair.winner, l, hm, not_lt.mpr (by linarith : mid-e ≤ mid+e)]
    refine (iInf_le (fun z : Alt ↦ J w z.val) ⟨l,hal⟩).trans_eq ?_
    have h1 : (m.val.1 - (mid-e))^2 = (Δ/2+e)^2 := by dsimp [Δ,mid]; ring
    have h2 : (m.val.2 - (mid+e))^2 = (Δ/2+e)^2 := by dsimp [Δ,mid]; ring
    simp only [J, l, h1, h2, ← add_mul, hsum, one_mul]
  let w := PMF.ofFintype (fun _ : Fin 2 ↦ ENNReal.ofReal (1/2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  have hlower : ENNReal.ofReal (Δ^2/8) ≤ ⨅ l : Alt, J w l.val := by
    refine le_iInf fun l ↦ ?_
    have ho : l.val.val.1 ≤ l.val.val.2 := by
      by_contra! hv; exact l.property (by simp [GaussianMeanPair.winner, hm, hv])
    let a := m.val.1 - l.val.val.1
    let b := m.val.2 - l.val.val.2
    have hΔ : 0 ≤ Δ := sub_nonneg.mpr hm.le
    have hd : Δ ≤ a-b := by dsimp [Δ,a,b]; linarith
    have hpoly : Δ^2/8 ≤ (1/2)*(a^2/2) + (1/2)*(b^2/2) := by
      nlinarith [sq_nonneg (a+b), sq_le_sq' (by linarith : -(a-b) ≤ Δ) hd]
    calc _ ≤ ENNReal.ofReal ((1/2)*(a^2/2) + (1/2)*(b^2/2)) := ENNReal.ofReal_le_ofReal hpoly
         _ = J w l.val := by
           rw [ENNReal.ofReal_add (by positivity) (by positivity)]
           simp only [J, w, PMF.ofFintype_apply, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
           rfl
  rw [hrew, le_antisymm (iSup_le hupper)
    (hlower.trans (le_iSup (fun v : PMF (Fin 2) ↦ ⨅ l : Alt, J v l.val) w))]
  rw [← ENNReal.ofReal_inv_of_pos (by dsimp [Δ]; positivity : 0 < Δ^2/8)]
  rw [inv_div]

end Cslib.MachineLearning.Bandit
