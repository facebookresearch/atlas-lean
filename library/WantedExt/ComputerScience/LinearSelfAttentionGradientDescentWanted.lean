/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.InContextLearning
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace WantedExt.ComputerScience.LinearSelfAttentionGradientDescentWanted

open scoped BigOperators

noncomputable section

/-- **Feature key-query block.** For $\Gamma \in \mathbb{R}^{d \times d}$,
$\operatorname{featureBlock}(\Gamma)=\operatorname{diag}(\Gamma,0)$, with the label
coordinate last. Source: von Oswald et al., *Transformers learn in-context by gradient
descent*, ICML 2023, Proposition 1; Ahn et al., *Transformers learn to implement
preconditioned gradient descent for in-context learning*, NeurIPS 2023, Section 4, Lemma 1. -/
def featureBlock {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks Γ 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ))

/-- **Label value block.** For $a \in \mathbb{R}$,
$\operatorname{labelBlock}(a)=\operatorname{diag}(0_d,a)$, with the label coordinate last.
Source: von Oswald et al., *Transformers learn in-context by gradient descent*, ICML 2023,
Proposition 1. -/
def labelBlock (d : ℕ) (a : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.diagonal (Fin.lastCases a (fun _ => 0))

/-- **Masked residual linear self-attention.** For $P=W_PW_V$, $K=W_K^\top W_Q$ and
$E \in \mathbb{R}^{(d+1)\times(n+1)}$, this is
$E+n^{-1}PEME^\top KE$, where $M=\operatorname{diag}(I_n,0)$ masks the query from acting
as a key or value. Source: von Oswald et al., *Transformers learn in-context by gradient
descent*, ICML 2023, Proposition 1; Ahn et al., *Transformers learn to implement
preconditioned gradient descent for in-context learning*, NeurIPS 2023, Section 2. -/
def maskedResidualLinearAttention {d n : ℕ}
    (P K : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (E : Matrix (Fin (d + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (d + 1)) (Fin (n + 1)) ℝ :=
  E + (n : ℝ)⁻¹ •
    (P * E * Matrix.diagonal (Fin.lastCases (0 : ℝ) (fun _ : Fin n => 1)) *
      E.transpose * K * E)

/-- **In-context empirical squared loss.** For covariates $x_0,\ldots,x_{n-1},x_q$ and
training labels $y_0,\ldots,y_{n-1}$, this is
$\widehat L_n(w)=(2n)^{-1}\sum_{i=0}^{n-1}(\langle w,x_i\rangle-y_i)^2$ on Euclidean
$\mathbb{R}^d$. The query does not occur in the sum. Source: von Oswald et al.,
*Transformers learn in-context by gradient descent*, ICML 2023, Proposition 1. -/
def inContextSquaredLoss {d n : ℕ} (x : Fin (n + 1) → Fin d → ℝ)
    (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * (n : ℝ))⁻¹ *
    ∑ i : Fin n, (dotProduct (WithLp.ofLp w) (x i.castSucc) - y i) ^ 2

/-- **Linear self-attention implements gradient descent.** Let $d,n\ge1$, $\eta>0$ and
$E=[(x_0,y_0)^\top\ \cdots\ (x_{n-1},y_{n-1})^\top\ (x_q,0)^\top]$. Choose
$W_K^\top W_Q=\operatorname{diag}(I_d,0)$ and
$W_PW_V=\operatorname{diag}(0_d,\eta)$. For
$\widehat L_n(w)=(2n)^{-1}\sum_i(\langle w,x_i\rangle-y_i)^2$ and
$w_1=0-\eta\nabla\widehat L_n(0)$, one masked residual layer has bottom-right entry
$\langle(\eta/n)\sum_i y_i x_i,x_q\rangle=\langle w_1,x_q\rangle$, with
$w_1=(\eta/n)\sum_i y_i x_i$.

With $W_PW_V=\operatorname{diag}(0_d,-\eta)$, training label $j$ becomes
$y_j-\langle w_1,x_j\rangle$. For every $T\ge0$, stacking $T$ identical layers with this
negative sign preserves the covariates, gives training residuals
$y_j-\langle w_T,x_j\rangle$, and has negated query-label entry
$\langle w_T,x_q\rangle$, where $w_0=0$ and
$w_{t+1}=w_t-\eta\nabla\widehat L_n(w_t)$. Replacing $I_d$ by any symmetric
$\Gamma\in\mathbb{R}^{d\times d}$ gives the same training residuals and negated query
readout for $w_0^\Gamma=0$ and
$w_{t+1}^\Gamma=w_t^\Gamma-\eta\Gamma\nabla\widehat L_n(w_t^\Gamma)$.

Sources: J. von Oswald et al., *Transformers learn in-context by gradient descent*,
ICML 2023, PMLR 202, 35151–35174, Proposition 1,
https://proceedings.mlr.press/v202/von-oswald23a.html;
K. Ahn, X. Cheng, H. Daneshmand and S. Sra, *Transformers learn to implement preconditioned
gradient descent for in-context learning*, NeurIPS 2023, Sections 2 and 4, Lemma 1,
https://proceedings.neurips.cc/paper_files/paper/2023/hash/8ed3d610ea4b68e7afb30ea7d01422c6-Abstract-Conference.html. -/
theorem_wanted linear_self_attention_implements_gradient_descent
    (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (η : ℝ) (hη : 0 < η)
    (x : Fin (n + 1) → Fin d → ℝ) (y : Fin n → ℝ)
    (E : Matrix (Fin (d + 1)) (Fin (n + 1)) ℝ)
    (hfeatures : ∀ r : Fin d, ∀ c : Fin (n + 1), E r.castSucc c = x c r)
    (hlabels : ∀ i : Fin n, E (Fin.last d) i.castSucc = y i)
    (hquery : E (Fin.last d) (Fin.last n) = 0)
    (WP WV WK WQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hkeyQuery : WK.transpose * WQ = featureBlock (1 : Matrix (Fin d) (Fin d) ℝ))
    (hvalue : WP * WV = labelBlock d η) :
    let L := inContextSquaredLoss x y
    let xq := x (Fin.last n)
    let w₁ : EuclideanSpace ℝ (Fin d) := 0 - η • gradient L 0
    let Eplus := maskedResidualLinearAttention (WP * WV) (WK.transpose * WQ) E
    let negativeLayer := maskedResidualLinearAttention (labelBlock d (-η))
      (featureBlock (1 : Matrix (Fin d) (Fin d) ℝ))
    let gdStep := fun w : EuclideanSpace ℝ (Fin d) => w - η • gradient L w
    let w := fun T : ℕ => gdStep^[T] 0
    w₁ = WithLp.toLp 2 ((η / (n : ℝ)) • ∑ i : Fin n, y i • x i.castSucc) ∧
    Eplus (Fin.last d) (Fin.last n) =
      dotProduct ((η / (n : ℝ)) • ∑ i : Fin n, y i • x i.castSucc) xq ∧
    Eplus (Fin.last d) (Fin.last n) = dotProduct (WithLp.ofLp w₁) xq ∧
    (∀ j : Fin n, negativeLayer E (Fin.last d) j.castSucc =
      y j - dotProduct (WithLp.ofLp w₁) (x j.castSucc)) ∧
    (∀ T : ℕ, let ET := negativeLayer^[T] E
      (∀ r : Fin d, ∀ c : Fin (n + 1), ET r.castSucc c = x c r) ∧
      (∀ j : Fin n, ET (Fin.last d) j.castSucc =
        y j - dotProduct (WithLp.ofLp (w T)) (x j.castSucc)) ∧
      -ET (Fin.last d) (Fin.last n) = dotProduct (WithLp.ofLp (w T)) xq) ∧
    (∀ (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.IsSymm),
      let preconditionedStep := fun w : EuclideanSpace ℝ (Fin d) =>
        w - η • WithLp.toLp 2 (Γ.mulVec (WithLp.ofLp (gradient L w)))
      ∀ T : ℕ,
        let ET := (maskedResidualLinearAttention (labelBlock d (-η))
          (featureBlock Γ))^[T] E
        let wT := preconditionedStep^[T] 0
        (∀ j : Fin n, ET (Fin.last d) j.castSucc =
          y j - dotProduct (WithLp.ofLp wT) (x j.castSucc)) ∧
        -ET (Fin.last d) (Fin.last n) = dotProduct (WithLp.ofLp wT) xq)

end

end WantedExt.ComputerScience.LinearSelfAttentionGradientDescentWanted
