/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Classification.LogisticSVM
public import CSLibExt.MachineLearning.PerceptronHinge
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Eliminating slacks in the affine soft-margin SVM

The slack program charges the mean slack. Its reduction to `svmObjective`, which sums
the hinge losses, therefore uses the penalty coefficient $m\lambda$ before division by $m$.
-/

@[expose] public section

namespace Cslib.MachineLearning.LogisticSVM

open Matrix

variable {m d : ℕ}

/-- The cost of slacks $\xi$ and weights $w$ is $\lambda\|w\|_2^2$ plus the mean slack.
The intercept incurs no penalty. For an empty sample the slack term is zero. -/
noncomputable def svmSlackCost (lam : ℝ) (w : Fin d → ℝ) (ξ : Fin m → ℝ) : ℝ :=
  lam * (w ⬝ᵥ w) + (∑ i, ξ i) / m

variable (X : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)

/-- The hinge loss of row $i$ is $\max(0,1-y_i(x_i^\top w+b))$ for weights $w$,
intercept $b$ and real labels $y$. -/
noncomputable def svmHinge (w : Fin d → ℝ) (b : ℝ) (i : Fin m) : ℝ :=
  max 0 (1 - y i * ((X *ᵥ w) i + b))

/-- The affine SVM constraints require $\xi_i \ge 0$ and $y_i(x_i^\top w+b) \ge 1-\xi_i$
for every training row $i$. -/
def HasSVMMargins (w : Fin d → ℝ) (b : ℝ) (ξ : Fin m → ℝ) : Prop :=
  ∀ i, 0 ≤ ξ i ∧ 1 - ξ i ≤ y i * ((X *ᵥ w) i + b)

/-- With Boolean labels encoded by their signs, the affine hinge at any row equals
the perceptron hinge at margin one with a constant feature of weight $b$. -/
theorem svmHinge_eq_hingeLoss (t : Fin m → Bool) (w : Fin d → ℝ) (b : ℝ) (i : Fin m) :
    svmHinge X (fun j ↦ Perceptron.sign (t j)) w b i =
      Perceptron.hingeLoss (vecCons b w) 1 (vecCons 1 (X i), t i) := by
  simp only [svmHinge, Perceptron.hingeLoss, cons_dotProduct_cons, mul_one, mulVec]
  rw [dotProduct_comm, add_comm _ b]

/-- At any weights and intercept, the SVM slack constraints hold exactly when each
slack is at least the corresponding hinge loss. -/
theorem hasSVMMargins_iff (w : Fin d → ℝ) (b : ℝ) (ξ : Fin m → ℝ) :
    HasSVMMargins X y w b ξ ↔ svmHinge X y w b ≤ ξ := by
  simp only [HasSVMMargins, Pi.le_def, svmHinge, max_le_iff]
  exact forall_congr' fun _ ↦ and_congr_right fun _ ↦ sub_le_comm

/-- With $m > 0$ examples and any real coefficient $\lambda$, the cost at the hinge slacks
equals the sum-based SVM objective with coefficient $m\lambda$ divided by $m$. -/
theorem svmSlackCost_svmHinge (hm : 0 < m) (lam : ℝ) (w : Fin d → ℝ) (b : ℝ) :
    svmSlackCost lam w (svmHinge X y w b) = svmObjective X y (m * lam) w b / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  unfold svmSlackCost svmHinge svmObjective
  rw [add_div, mul_assoc (m : ℝ), mul_div_cancel_left₀ _ hm'.ne', add_comm]

private lemma min_slacks_iff (hm : 0 < m) (lam : ℝ) (w : Fin d → ℝ) (b : ℝ) (ξ : Fin m → ℝ) :
    (svmHinge X y w b ≤ ξ ∧ ∀ v c ζ, svmHinge X y v c ≤ ζ →
      svmSlackCost lam w ξ ≤ svmSlackCost lam v ζ) ↔
    (∀ v c, svmSlackCost lam w (svmHinge X y w b) ≤ svmSlackCost lam v (svmHinge X y v c)) ∧
      ξ = svmHinge X y w b := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmono (v : Fin d → ℝ) : StrictMono (svmSlackCost (m := m) lam v) :=
    fun _ _ hlt ↦ add_lt_add_right (div_lt_div_of_pos_right (Fintype.sum_strictMono hlt) hm') _
  constructor
  · rintro ⟨hξ, hmin⟩
    have heq := hξ.eq_or_lt.resolve_right fun hlt ↦ (hmono w hlt).not_ge (hmin w b _ le_rfl)
    subst ξ
    exact ⟨fun v c ↦ hmin v c _ le_rfl, rfl⟩
  · rintro ⟨hmin, rfl⟩
    exact ⟨le_rfl, fun v c ζ hζ ↦ (hmin v c).trans ((hmono v).monotone hζ)⟩

/-- **Slack and hinge formulations of affine soft-margin SVM.** For $m,d \ge 1$, a real
$m \times d$ design, labels in $\{-1,1\}$ and $\lambda > 0$, a triple $(w,b,\xi)$ minimizes
$\lambda\|w\|_2^2 + (\sum_i \xi_i)/m$ subject to $\xi_i \ge 0$ and
$y_i(x_i^\top w+b) \ge 1-\xi_i$
if and only if $(w,b)$ minimizes $\lambda\|w\|_2^2$ plus the mean hinge loss and every $\xi_i$
equals its hinge loss. The intercept $b$ is unpenalized.

The assumptions `_hd`, `_hy` and `_hlam` retain the dimension, label and regularization
conditions of the SVM program. Eliminating slacks uses only positivity of the sample size.

Source: [S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory
to Algorithms* (§15.2, (15.4), (15.5) and Claim 15.5 with its proof,
p. 207)][shalevshwartz2014understanding] (not read; unverified). -/
theorem isMin_svmSlackCost_iff (lam : ℝ) (_hd : 0 < d) (hm : 0 < m)
    (_hy : ∀ i, y i = -1 ∨ y i = 1) (_hlam : 0 < lam)
    (w : Fin d → ℝ) (b : ℝ) (ξ : Fin m → ℝ) :
    (HasSVMMargins X y w b ξ ∧ ∀ v c ζ, HasSVMMargins X y v c ζ →
      svmSlackCost lam w ξ ≤ svmSlackCost lam v ζ) ↔
    (∀ v c, svmObjective X y (m * lam) w b / m ≤ svmObjective X y (m * lam) v c / m) ∧
      ξ = svmHinge X y w b := by
  simpa only [hasSVMMargins_iff, ← svmSlackCost_svmHinge X y hm] using
    min_slacks_iff X y hm lam w b ξ

end Cslib.MachineLearning.LogisticSVM
