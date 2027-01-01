/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.InContextLearning
public import CSLibExt.MachineLearning.LinearSelfAttentionGradientDescent
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Optimal single-layer linear attention on Gaussian regression prompts

For $d,n\ge 1$, the task vector, the $n$ inputs, the query and the training errors are independent
centered Gaussians. With common positive definite input and query covariance $S$, the target
covers a standard task prior without noise, or positive common noise variance with task
covariance $S^{-1}$ (including $S=I$). It compares masked layers with readout bilinear in the
mean of the label-weighted inputs and the query, using nonzero reciprocal block scalings for
the proposed minimizers.
-/

public section

namespace Cslib.MachineLearning.InContextLearning

open MeasureTheory ProbabilityTheory
open WantedExt.ComputerScience.LinearSelfAttentionGradientDescentWanted
open scoped ENNReal

/-- **Optimal linear attention as a gradient step.** Let $d,n\ge 1$. Independently draw the task
vector $w\sim N(0,B)$, the $n$ training inputs and query from $N(0,S)$, and the $n$ errors
$\varepsilon_i\sim N(0,\sigma^2)$. The training labels are $y_i=w^\top x_i+\varepsilon_i$.
The risk is the expected squared error against $w^\top x_q$; adding the error row to the
noiseless prompt leaves the masked query entry zero.

Minimize over pairs $P=W_PW_V$, $Q=W_K^\top W_Q$ whose masked residual layer has query
readout $(\Gamma h)^\top x_q$ for some fixed real matrix $\Gamma$ on every prompt, where
$h=n^{-1}\sum_i y_i x_i$. A step with matrix $G$ uses
$Gh=0-G\nabla\widehat L_n(0)$ for the empirical loss $\sum_i(w^\top x_i-y_i)^2/(2n)$.
In each case below, $P=\operatorname{diag}(0_d,a)$ and $Q=\operatorname{diag}(a^{-1}G,0)$
for any real $a\ne 0$ attain the minimum and predict $(Gh)^\top x_q$.

* If $S$ is symmetric positive definite, $B=I$ and $\sigma=0$, then
  $G=((n+1)S/n+\operatorname{tr}(S)I/n)^{-1}$ attains a global minimum.
* If $S=B=I$ and $\sigma>0$, every global minimizer predicts with the same optimal step
  $G=\frac{n}{n+d+1+\sigma^2}I$ in this loss normalization.
* If $S$ is symmetric positive definite, $B=S^{-1}$ and $\sigma>0$, there is a positive
  scalar $\eta$ such that every global minimizer predicts with $G=\eta S^{-1}$.

The page names the optimal scalar in the second case by reference. Its value here is computed
from the stated Gaussian model, not transcribed from the cited paper.

Source: ATLAS, *Global minimizers of single-layer linear attention implement preconditioned GD*,
items 1–3. The page cites K. Ahn, X. Cheng, H. Daneshmand and S. Sra, *Transformers learn to
implement preconditioned gradient descent for in-context learning*, NeurIPS 2023, Theorem 1,
Equation (6) (not read; unverified).

Source: A. Mahankali, T. B. Hashimoto and T. Ma, *One step of gradient descent is provably the
optimal in-context learner with one layer of linear self-attention*, ICLR 2024, Theorems 1
and 2, as cited on the same page (not read; unverified). -/
theorem_wanted optimal_linear_attention_preconditioned_gradient_descent
    (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    let Mat := Matrix (Fin d) (Fin d) ℝ
    let Block := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
    let prompt (x : Fin (n + 1) → Fin d → ℝ) (y : Fin n → ℝ) :
        Matrix (Fin (d + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j => Fin.lastCases (Fin.lastCases 0 y j) (fun k => x j k) i
    let readout (θ : Block × Block) (E : Matrix (Fin (d + 1)) (Fin (n + 1)) ℝ) :=
      maskedResidualLinearAttention θ.1 θ.2 E (Fin.last d) (Fin.last n)
    let normal (S : Mat) := (multivariateGaussian 0 S).map (fun z => z.ofLp)
    let risk (S B : Mat) (σ : ℝ) (θ : Block × Block) : ℝ≥0∞ :=
      ∫⁻ ε : Fin n → ℝ,
        (promptEncodingAndPopulationRisk d n hd hn (normal B) (normal S)
          (fun p E => readout p (E + prompt 0 ε)) (by
            intro p
            unfold readout maskedResidualLinearAttention
            apply Continuous.measurable
            fun_prop)).2 θ ∂(Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal)
    let h (x : Fin (n + 1) → Fin d → ℝ) (y : Fin n → ℝ) :=
      (n : ℝ)⁻¹ • ∑ i : Fin n, y i • x i.castSucc
    let predicts (θ : Block × Block) (G : Mat) : Prop :=
      ∀ x y, readout θ (prompt x y) = dotProduct (G.mulVec (h x y)) (x (Fin.last n))
    let admissible := {θ | ∃ G, predicts θ G}
    let attains (R : Block × Block → ℝ≥0∞) (G : Mat) : Prop :=
      (∀ x y, G.mulVec (h x y) = 0 - G.mulVec (gradient (inContextSquaredLoss x y) 0).ofLp) ∧
      ∀ a : ℝ, a ≠ 0 →
        let θ := (labelBlock d a, featureBlock (a⁻¹ • G))
        predicts θ G ∧ IsMinOn R admissible θ
    let characterizes (R : Block × Block → ℝ≥0∞) (G : Mat) : Prop :=
      attains R G ∧ ∀ θ ∈ admissible, IsMinOn R admissible θ → predicts θ G
    (∀ S : Mat, S.PosDef → attains (risk S 1 0)
      ((((n : ℝ) + 1) / n) • S + (S.trace / n) • (1 : Mat))⁻¹) ∧
    (∀ σ : ℝ, 0 < σ → characterizes (risk 1 1 σ)
      (((n : ℝ) / (n + d + 1 + σ ^ 2)) • (1 : Mat))) ∧
    ∀ S : Mat, S.PosDef → ∀ σ : ℝ, 0 < σ →
      ∃ η : ℝ, 0 < η ∧ characterizes (risk S S⁻¹ σ) (η • S⁻¹)

end Cslib.MachineLearning.InContextLearning
