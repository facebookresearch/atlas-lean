/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.LeaveOneOutBaseline
public import CSLibExt.MachineLearning.PreferenceDisplacement
import Mathlib.Tactic.Module

/-!
# With rewards 0 and 1 the leave-one-out policy gradient is a sum over right–wrong pairs

A policy samples $K \ge 2$ answers to a prompt, a verifier gives each the reward $0$ or $1$, and the
leave-one-out direction weights the score $s_i = \nabla \log \pi(y_i)$ of each sample by its reward
minus the mean reward of the other samples, and averages over the $K$ samples. This direction is
$\frac{1}{K(K-1)}$ times the sum, over every pair of a right and a wrong sample, of
$s_{\mathrm{right}} - s_{\mathrm{wrong}}$; pairs of equal reward contribute nothing. For log-linear
policies and $\beta \ne 0$, the leave-one-out direction is $-2/(\beta K (K-1))$ times the sum of the
gradients of the DPO losses of these pairs at the reference, with the current policy as reference;
for $\beta > 0$ it is a descent direction of the sum of these losses.

* `leaveOneOutDirection_binary`: the right–wrong pair form of the leave-one-out direction of
  `LeaveOneOutBaseline`, derived from the group-relative direction of `GroupRelativeReinforce` by
  `direction_eq_smul_leaveOneOutDirection` and from the pair identity `sum_Ioi_sub_mul_sub`.
* `leaveOneOutDirection_eq_dpo`: the comparison with the gradients of the DPO losses of
  `PreferenceDisplacement` at the reference.

**Reading.** With $K = 2$ samples, one right and one wrong, and $\beta = 1$, the leave-one-out
direction is minus the gradient of the DPO loss of the pair at the reference (tests).

## References

* W. Kool, H. van Hoof and M. Welling, *Buy 4 REINFORCE Samples, Get a Baseline for Free!*, ICLR
  Workshop, 2019.
* A. Ahmadian, C. Cremer, M. Gallé, M. Fadaee, J. Kreutzer, O. Pietquin, A. Üstün and S. Hooker,
  *Back to Basics: Revisiting REINFORCE-Style Optimization for Learning from Human Feedback in
  LLMs*, ACL, 2024.
* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS, 2023.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.LeaveOneOutPairs

open scoped InnerProductSpace
open Finset InnerProductSpace Cslib.MachineLearning.LeaveOneOutBaseline
  Cslib.MachineLearning.GroupRelativeReinforce Cslib.MachineLearning.PreferenceDisplacement
open scoped Gradient

variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- with rewards `0` and `1`, the sum over the pairs `i < j` of `(rᵢ - rⱼ)(vᵢ - vⱼ)` is the sum
-- over the pairs of a right and a wrong sample of `v_right - v_wrong`
private theorem sum_Ioi_binary {K : ℕ} (r : Fin K → ℝ) (hr : ∀ i, r i = 0 ∨ r i = 1)
    (v : Fin K → ℝ) :
    ∑ i, ∑ j ∈ Ioi i, (r i - r j) * (v i - v j) =
      ∑ i with r i = 1, ∑ j with r j = 0, (v i - v j) := by
  set g : Fin K → Fin K → ℝ := fun i j => if r i = 1 ∧ r j = 0 then v i - v j else 0
  have hsplit : ∀ i j, (r i - r j) * (v i - v j) = g j i + g i j := fun i j => by
    rcases hr i with hi | hi <;> rcases hr j with hj | hj <;> simp [g, hi, hj]
  simp only [hsplit]
  rw [sum_sum_Ioi_add_eq_sum_sum_off_diag g]
  have hdiag : ∀ i, ∑ j ∈ ({i} : Finset (Fin K))ᶜ, g j i = ∑ j, g j i := fun i => by
    rw [compl_singleton, sum_erase _ (by simp [g])]
  simp only [hdiag]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [sum_filter]; exact sum_congr rfl fun j _ => by simp [g, hi]
  · exact sum_eq_zero fun j _ => by simp [g, hi]

-- with rewards `0` and `1`, the weighting by the reward minus the group mean is `1/K` times the
-- sum, over the pairs of a right and a wrong sample, of the right vector minus the wrong one:
-- the case of rewards `0` and `1` of `sum_Ioi_sub_mul_sub`, tested against every vector
private theorem sum_centered_binary {K : ℕ} (r : Fin K → ℝ) (hr : ∀ i, r i = 0 ∨ r i = 1)
    (s : Fin K → E) :
    ∑ i, (r i - 1 / (K : ℝ) * ∑ j, r j) • s i =
      (1 / (K : ℝ)) • ∑ i with r i = 1, ∑ j with r j = 0, (s i - s j) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  refine ext_inner_left ℝ fun w => ?_
  have h := sum_Ioi_sub_mul_sub r (fun i => ⟪w, s i⟫_ℝ)
  rw [sum_Ioi_binary r hr] at h
  simp only [inner_sum, inner_smul_right, inner_sub_right] at h ⊢
  rw [h]
  field_simp
  exact sum_congr rfl fun x _ => by ring

variable [CompleteSpace E]

/-- **For $K \ge 2$ samples with rewards $0$ and $1$, the leave-one-out direction is
$\frac{1}{K(K-1)}$ times the sum, over every pair of a right and a wrong sample, of the right score
minus the wrong one.** For a real Hilbert space $E$, $K \ge 2$, a function $\pi_\theta(y \mid x)$ of
a parameter $\theta \in E$, rewards $r$ with values in $\{0, 1\}$, a prompt $x$, samples
$y_1, \dots, y_K$ and a parameter $\theta$, the leave-one-out direction, the mean over the $K$
samples of the score weighted by the reward minus the mean reward of the other samples, equals
$\frac{1}{K(K-1)} \sum_{r(x, y_i) = 1} \sum_{r(x, y_j) = 0} (s_i - s_j)$ with
$s_i = \nabla \log \pi_\theta(y_i \mid x)$; pairs of equal reward contribute nothing.

Source: derived here, for the leave-one-out direction of W. Kool, H. van Hoof and M. Welling, *Buy 4
REINFORCE Samples, Get a Baseline for Free!*, ICLR Workshop, 2019, and A. Ahmadian, C. Cremer, M.
Gallé, M. Fadaee, J. Kreutzer, O. Pietquin, A. Üstün and S. Hooker, *Back to Basics: Revisiting
REINFORCE-Style Optimization for Learning from Human Feedback in LLMs*, ACL, 2024, in substance. -/
theorem leaveOneOutDirection_binary {K : ℕ} (hK : 2 ≤ K) (π : E → X → Y → ℝ) (r : X → Y → ℝ)
    (hr : ∀ x y, r x y = 0 ∨ r x y = 1) (x : X) (y : Fin K → Y) (θ : E) :
    leaveOneOutDirection π r x y θ =
      (1 / (K * ((K : ℝ) - 1))) • ∑ i with r x (y i) = 1, ∑ j with r x (y j) = 0,
        (∇ (fun θ => Real.log (π θ x (y i))) θ - ∇ (fun θ => Real.log (π θ x (y j))) θ) := by
  have hK1 : ((K : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hK0 : (K : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h : leaveOneOutDirection π r x y θ = ((K : ℝ) / (K - 1)) • direction π r x y θ := by
    rw [direction_eq_smul_leaveOneOutDirection, smul_smul,
      show (K : ℝ) / (K - 1) * ((K - 1) / K) = 1 by field_simp, one_smul]
  rw [h, direction, sum_centered_binary (fun i => r x (y i)) (fun i => hr x (y i)), smul_smul,
    smul_smul]
  congr 1
  field_simp

-- the log-probability of a log-linear policy is its score minus the log-partition function, whose
-- gradient is some vector `g`; the difference of two log-probabilities has the gradient
-- `φ w - φ l`
private theorem gradient_log_logLinear_sub [Fintype Y] [Nonempty Y] (φ : Y → E) (θ : E)
    (w l : Y) :
    ∇ (fun θ => Real.log (logLinear φ θ w)) θ - ∇ (fun θ => Real.log (logLinear φ θ l)) θ =
      φ w - φ l := by
  set A : E →L[ℝ] (Y → ℝ) := ContinuousLinearMap.pi fun z => innerSL ℝ (φ z)
  have hA : ∀ θ' : E, A θ' = fun z => ⟪θ', φ z⟫_ℝ := fun θ' => by
    funext z; simp [A, real_inner_comm]
  set L : E → ℝ := fun θ' => Real.logSumExp (fun z => ⟪θ', φ z⟫_ℝ)
  have hLd : DifferentiableAt ℝ L θ := by
    have h := (Real.hasFDerivAt_logSumExp (A θ)).comp θ A.hasFDerivAt
    have hL : L = Real.logSumExp ∘ A := by funext θ'; simp [L, hA]
    rw [hL]; exact h.differentiableAt
  have hlin : ∀ y, HasGradientAt (fun θ' : E => ⟪θ', φ y⟫_ℝ) (φ y) θ := fun y => by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (innerSL ℝ (φ y)).hasFDerivAt (x := θ) using 1
    · funext θ'; simp [real_inner_comm]
    · ext v; simp
  have hf : ∀ y, HasGradientAt (fun θ' => Real.log (logLinear φ θ' y)) (φ y - ∇ L θ) θ :=
    fun y => by
      have hfun : (fun θ' => Real.log (logLinear φ θ' y)) = fun θ' => ⟪θ', φ y⟫_ℝ - L θ' :=
        funext fun θ' => Real.log_softmax _ y
      rw [hfun, hasGradientAt_iff_hasFDerivAt, map_sub]
      exact (hasGradientAt_iff_hasFDerivAt.1 (hlin y)).sub
        (hasGradientAt_iff_hasFDerivAt.1 hLd.hasGradientAt)
  rw [(hf w).gradient, (hf l).gradient]
  abel

/-- **For log-linear policies, rewards $0$ and $1$, $K \ge 2$ and $\beta \ne 0$, the leave-one-out
direction is $-2/(\beta K(K-1))$ times the sum of the gradients of the DPO losses of the pairs of a
right and a wrong sample, at the reference.** For a real Hilbert space $E$, a nonempty finite set of
answers with features $\phi$, the log-linear policies
$\pi_\theta(y) \propto e^{\langle \theta, \phi(y) \rangle}$, rewards in $\{0, 1\}$, $K \ge 2$,
$\beta \ne 0$, a prompt $x$, samples $y_1, \dots, y_K$ and a parameter $\theta$, the leave-one-out
direction at $\theta$ equals $-2/(\beta K (K-1))$ times the sum, over every pair of a right sample
$y_i$ and a wrong sample $y_j$, of the gradient at $\theta$ of the DPO loss of the pair $(y_i, y_j)$
with reference $\theta$. For $\beta > 0$ the factor is negative, so the direction is a descent
direction of the sum of the DPO losses of these pairs, with the current policy as reference.

Source: derived here, with the DPO loss of R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S.
Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*,
NeurIPS, 2023, in substance. -/
theorem leaveOneOutDirection_eq_dpo [Fintype Y] [Nonempty Y] {K : ℕ} (hK : 2 ≤ K) {β : ℝ}
    (hβ : β ≠ 0) (φ : Y → E) (r : X → Y → ℝ) (hr : ∀ x y, r x y = 0 ∨ r x y = 1) (x : X)
    (y : Fin K → Y) (θ : E) :
    leaveOneOutDirection (fun θ _ => logLinear φ θ) r x y θ =
      (-(2 / (β * K * ((K : ℝ) - 1)))) •
        ∑ i with r x (y i) = 1, ∑ j with r x (y j) = 0, ∇ (dpoLoss β φ θ (y i) (y j)) θ := by
  have hK1 : ((K : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hK0 : (K : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  -- at the reference, the gradient of the DPO loss of a pair is `-(β/2) (φ w - φ l)`
  have hdpo : ∀ w l, ∇ (dpoLoss β φ θ w l) θ = (-(β / 2)) • (φ w - φ l) := fun w l => by
    rw [(hasGradientAt_dpoLoss β φ θ w l θ).2.gradient, sub_self, inner_zero_left, mul_zero,
      neg_zero, Real.sigmoid_zero]
    congr 1
  rw [leaveOneOutDirection_binary hK _ r hr x y θ]
  simp only [gradient_log_logLinear_sub, hdpo, ← smul_sum, smul_smul]
  congr 1
  field_simp

end Cslib.MachineLearning.VerifiableRewards.LeaveOneOutPairs
