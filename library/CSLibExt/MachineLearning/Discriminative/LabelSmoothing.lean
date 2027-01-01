/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Discriminative.LogisticRegression
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The floor of the label-smoothed loss and the logits that reach it

A classifier with $K \ge 1$ classes gives an example the logits $z \in \mathbb{R}^K$ and, for the
label $y$, the cross-entropy $\log \sum_c e^{z_c} - z_y$. Label smoothing with
$0 < \varepsilon \le 1$ replaces the label by the smoothed target $q_\varepsilon$, equal to
$1 - \varepsilon + \varepsilon / K$ on $y$ and to $\varepsilon / K$ on every other class, and trains
on the cross-entropy against $q_\varepsilon$. For one example with a given label, this loss is at
least the entropy of $q_\varepsilon$, $H = -a \log a - (K - 1) b \log b$ with
$a = 1 - \varepsilon + \varepsilon / K$ and $b = \varepsilon / K$, whatever the logits, and it
equals $H$ exactly when the logit of $y$ minus every other logit is
$\log(1 + K(1 - \varepsilon)/\varepsilon)$. Without smoothing the loss is positive for every logit
vector when $K \ge 2$, and gets below every positive number.

* `smoothedTarget`, `smoothedLoss`: the smoothed target and the loss of one example against it.
* `entropy_le_smoothedLoss`: for $K \ge 1$ classes, $0 < \varepsilon \le 1$ and one example with
  label $y$, the loss is at least the entropy $H$ of the smoothed target, given in closed form, with
  equality exactly when $z_y - z_j = \log(1 + K(1 - \varepsilon)/\varepsilon)$ for every $j \ne y$.
  For $K = 1$ the target is $1$ on the only class, $H = 0$, the loss is $0$ and the condition on the
  logits is empty (tests).
* `smoothedLoss_zero_pos_and_exists_lt`: for $K \ge 2$ classes, $\varepsilon = 0$ and one example,
  the loss is positive for every logit vector and takes values below every $\delta > 0$.

**Reading.** For $K \ge 1$, $0 < \varepsilon \le 1$ and one example with a given label, no logits
bring the loss below the entropy $H$ of the smoothed target; for $K = 2$, the label $0$ and
$\varepsilon = 1/2$ the floor is reached at the logits $(\log 3, 0)$ (test).

## References

* C. Szegedy, V. Vanhoucke, S. Ioffe, J. Shlens and Z. Wojna, *Rethinking the Inception architecture
  for computer vision*, CVPR 2016.
* R. Müller, S. Kornblith and G. Hinton, *When does label smoothing help?*, NeurIPS 2019.
-/

@[expose] public section

namespace Cslib.MachineLearning.LabelSmoothing

open Finset Real
open Cslib.MachineLearning.LogisticRegression (crossEntropy crossEntropy_eq_neg_log_softmax)

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- **The smoothed target.** For a finite set of $K$ classes, a weight $\varepsilon$ and a label
$y$, the target $(1 - \varepsilon) 1[i = y] + \varepsilon / K$ on the class $i$; there is a label,
so $K \ge 1$.

Source: for $0 \le \varepsilon \le 1$, the target of label smoothing with the uniform law in C.
Szegedy, V. Vanhoucke, S. Ioffe, J. Shlens and Z. Wojna, *Rethinking the Inception architecture for
computer vision*, CVPR 2016, written here for every real weight. -/
noncomputable def smoothedTarget (ε : ℝ) (y : C) (k : C) : ℝ :=
  (1 - ε) * (if k = y then 1 else 0) + ε / Fintype.card C

/-- **The loss of one example against the smoothed target.** For a finite set of classes, a weight
$\varepsilon$, a label $y$ and logits $z$, the weighted sum over the classes $i$ of the smoothed
target times the cross-entropy $\log \sum_c e^{z_c} - z_i$.

Source: for $0 \le \varepsilon \le 1$, the cross-entropy with label smoothing of C. Szegedy, V.
Vanhoucke, S. Ioffe, J. Shlens and Z. Wojna, *Rethinking the Inception architecture for computer
vision*, CVPR 2016, written here for every real weight. -/
noncomputable def smoothedLoss (ε : ℝ) (y : C) (z : C → ℝ) : ℝ :=
  ∑ k, smoothedTarget ε y k * crossEntropy k z

-- the smoothed target sums to one
private lemma sum_smoothedTarget [Nonempty C] (ε : ℝ) (y : C) :
    ∑ i, smoothedTarget ε y i = 1 := by
  have hK : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [smoothedTarget, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

-- the smoothed target on the label and on another class
private lemma smoothedTarget_self (ε : ℝ) (y : C) :
    smoothedTarget ε y y = 1 - ε + ε / Fintype.card C := by
  simp [smoothedTarget]

private lemma smoothedTarget_of_ne (ε : ℝ) {y j : C} (hj : j ≠ y) :
    smoothedTarget ε y j = ε / Fintype.card C := by
  simp [smoothedTarget, hj]

-- the number of classes other than the label
private lemma card_erase_eq (y : C) : (((univ.erase y).card : ℕ) : ℝ) = Fintype.card C - 1 := by
  rw [card_erase_of_mem (mem_univ y), card_univ, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨y⟩)]
  simp

/-- **For $K \ge 1$ classes, $0 < \varepsilon \le 1$ and one example with a given label, the loss
against the smoothed target is at least its entropy $H$, given in closed form, with equality exactly
when the logit of the label minus every other logit is $\log(1 + K(1 - \varepsilon)/\varepsilon)$.**
Let $C$ be a finite set of $K \ge 1$ classes, $0 < \varepsilon \le 1$, $y$ a label and $z$ logits,
and let $a = 1 - \varepsilon + \varepsilon/K$ and $b = \varepsilon/K$. Then the entropy
$\sum_i -q_i \log q_i$ of the smoothed target $q$ equals $H = -a \log a - (K - 1) b \log b$; the
loss of the example against $q$ is at least $H$; and it equals $H$ if and only if
$z_y - z_j = \log(1 + K(1 - \varepsilon)/\varepsilon)$ for every class $j \ne y$. For $K = 1$,
$H = 0$, the loss is $0$ and the condition is empty (tests).

Source: the bound by the entropy and its equality case are Gibbs' inequality; in substance, the
equal gaps between the logit of the label and the other logits at the optimum, for
$0 < \varepsilon < 1$, are in R. Müller, S. Kornblith and G. Hinton, *When does label smoothing
help?*, NeurIPS 2019. Derived here: the closed form of the entropy. -/
theorem entropy_le_smoothedLoss [Nonempty C] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (y : C)
    (z : C → ℝ) :
    ∑ i, negMulLog (smoothedTarget ε y i) =
        -(1 - ε + ε / Fintype.card C) * log (1 - ε + ε / Fintype.card C) -
          (Fintype.card C - 1) * (ε / Fintype.card C) * log (ε / Fintype.card C) ∧
      ∑ i, negMulLog (smoothedTarget ε y i) ≤ smoothedLoss ε y z ∧
      (smoothedLoss ε y z = ∑ i, negMulLog (smoothedTarget ε y i) ↔
        ∀ j ≠ y, z y - z j = log (1 + Fintype.card C * (1 - ε) / ε)) := by
  set K : ℝ := (Fintype.card C : ℝ) with hKdef
  have hK : 0 < K := Nat.cast_pos.2 Fintype.card_pos
  set q := smoothedTarget ε y with hq
  have hqpos : ∀ i, 0 < q i := fun i => by
    have h1 : 0 ≤ 1 - ε := by linarith
    have h2 : 0 < ε / K := div_pos hε0 hK
    simp only [hq, smoothedTarget, ← hKdef]
    split_ifs <;> nlinarith
  have hqsum : ∑ i, q i = 1 := sum_smoothedTarget ε y
  set p := Real.softmax z with hp
  have hppos : ∀ i, 0 < p i := fun i => Real.softmax_pos z i
  have hpsum : ∑ i, p i = 1 := Real.sum_softmax z
  -- the entropy in closed form
  have hH : ∑ i, negMulLog (q i) = -(1 - ε + ε / K) * log (1 - ε + ε / K) -
      (K - 1) * (ε / K) * log (ε / K) := by
    rw [← add_sum_erase _ _ (mem_univ y), hq, smoothedTarget_self,
      sum_congr rfl fun j hj => by rw [smoothedTarget_of_ne ε (ne_of_mem_erase hj)],
      sum_const, nsmul_eq_mul, card_erase_eq]
    simp only [negMulLog]
    ring
  -- the loss minus the entropy is the relative entropy of `q` to `p`
  have hloss : smoothedLoss ε y z = ∑ i, q i * -log (p i) := by
    simp only [smoothedLoss, hq, hp, crossEntropy_eq_neg_log_softmax]
  have hdiff : smoothedLoss ε y z - ∑ i, negMulLog (q i) = ∑ i, q i * log (q i / p i) := by
    rw [hloss, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [negMulLog, log_div (hqpos i).ne' (hppos i).ne']
    ring
  obtain ⟨hnn, hzero⟩ := Real.sum_mul_log_div_nonneg_eq_zero_iff q p (fun i => (hqpos i).le)
    (fun i => (hppos i).le) (fun i h => absurd h (hppos i).ne') (by rw [hqsum, hpsum])
  -- the gap of the logits that makes `p = q`
  have hL : ∀ j ≠ y, log (1 + K * (1 - ε) / ε) = log (q y) - log (q j) := fun j hj => by
    rw [← log_div (hqpos y).ne' (hqpos j).ne', hq, smoothedTarget_self, smoothedTarget_of_ne ε hj]
    congr 1
    field_simp
    ring
  refine ⟨hH, by linarith, ?_⟩
  rw [← sub_eq_zero, hdiff, hzero]
  constructor
  · intro h j hj
    rw [hL j hj, h y, h j, hp, Real.log_softmax, Real.log_softmax]
    ring
  · intro h i
    -- the logits are `log q` plus a constant
    have hz : ∀ k, z k = log (q k) + (z y - log (q y)) := fun k => by
      by_cases hk : k = y
      · subst hk; ring
      · have := h k hk
        rw [hL k hk] at this
        linarith
    have hexp : ∀ k, exp (z k) = q k * exp (z y - log (q y)) := fun k => by
      rw [hz k, exp_add, exp_log (hqpos k)]
    simp only [hp, Real.softmax, hexp, ← sum_mul, hqsum, one_mul]
    field_simp

/-- **For $K \ge 2$ classes and no smoothing ($\varepsilon = 0$), the loss of one example is
positive for every logit vector and takes values below every $\delta > 0$.** Let $C$ be a finite set
of $K \ge 2$ classes and $y$ a label. Then for every logit vector $z$ the loss of the example
against the target $1[i = y]$ is positive, and for every $\delta > 0$ some logit vector makes it
less than $\delta$.

Source: derived here. -/
theorem smoothedLoss_zero_pos_and_exists_lt (hK : 2 ≤ Fintype.card C) (y : C) :
    (∀ z, 0 < smoothedLoss 0 y z) ∧ ∀ δ > 0, ∃ z, smoothedLoss 0 y z < δ := by
  have : Nonempty C := ⟨y⟩
  have hloss : ∀ z, smoothedLoss 0 y z = crossEntropy y z := fun z => by
    simp only [smoothedLoss, smoothedTarget, sub_zero, one_mul, zero_div, add_zero, ite_mul,
      zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  obtain ⟨j, hj⟩ : ∃ j, j ≠ y := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := C) (by omega)
    by_cases ha : a = y
    · exact ⟨b, fun h => hab (ha.trans h.symm)⟩
    · exact ⟨a, ha⟩
  refine ⟨fun z => ?_, fun δ hδ => ?_⟩
  · rw [hloss, crossEntropy_eq_neg_log_softmax, neg_pos]
    refine log_neg (Real.softmax_pos z y) ?_
    have hsum := Real.sum_softmax z
    rw [← add_sum_erase _ _ (mem_univ y)] at hsum
    have : 0 < ∑ k ∈ univ.erase y, Real.softmax z k :=
      sum_pos (fun k _ => Real.softmax_pos z k) ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩⟩
    linarith
  · set K : ℝ := (Fintype.card C : ℝ) with hKdef
    have hK2 : (2 : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast hK
    have hKδ : 0 < K / δ := by positivity
    refine ⟨fun i => if i = y then log (K / δ) else 0, ?_⟩
    have hsum : ∑ i, exp (if i = y then log (K / δ) else 0) = K / δ + (K - 1) := by
      rw [← add_sum_erase _ _ (mem_univ y)]
      simp only [↓reduceIte, exp_log hKδ]
      have hrest : ∑ k ∈ univ.erase y, exp (if k = y then log (K / δ) else 0) =
          ∑ _k ∈ univ.erase y, (1 : ℝ) := sum_congr rfl fun k hk => by simp [ne_of_mem_erase hk]
      rw [hrest, sum_const, nsmul_eq_mul, mul_one, card_erase_eq]
    rw [hloss, crossEntropy, Real.logSumExp, hsum]
    simp only [↓reduceIte]
    have hpos : 0 < K / δ + (K - 1) := by linarith
    rw [← log_div hpos.ne' hKδ.ne']
    have hle := log_le_sub_one_of_pos (div_pos hpos hKδ)
    have heq : (K / δ + (K - 1)) / (K / δ) - 1 = (K - 1) * δ / K := by
      field_simp
      ring
    have hlt : (K - 1) * δ / K < δ := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

end Cslib.MachineLearning.LabelSmoothing
