/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# CROWN linear relaxation and backward bound propagation

CROWN bounds the output of a feedforward network on a set of inputs by affine functions of the
input. Each hidden neuron, whose pre-activation is known to lie in an interval $[l, u]$, has its
activation enclosed between two affine functions of the pre-activation on $[l, u]$. A linear
functional of the output is then carried backward through the layers: at each affine layer it is
composed with the weights and the bias, and at each hidden layer every coefficient is replaced,
according to its sign, by the lower or the upper affine function of its neuron.

## Main definitions

* `Cslib.MachineLearning.Robustness.AffineRelaxation`: affine bounding parameters of a neuron.
* `Cslib.MachineLearning.Robustness.crownReluRelaxation`: CROWN's parameters for an unstable ReLU
  neuron, the chord of the triangle above and a line of slope in $[0, 1]$ through the origin below.
* `Cslib.MachineLearning.Robustness.crownAdaptiveSlope`: the lower slope $1$ when $u > -l$ and $0$
  otherwise.
* `Cslib.MachineLearning.Robustness.crownLowerCoeff` and
  `Cslib.MachineLearning.Robustness.crownUpperCoeff`: the coefficients and the constants of the
  backward propagation of a lower and of an upper linear bound, layer by layer.

## Conventions

Layer widths are `d : ℕ → ℕ`; layer `k < L` has weights
`W k : Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ` and bias `b k`, the hidden layers are
`1 ≤ k ≤ L - 1`, and the output is the pre-activation of layer `L`. The coefficients at layer
`k` are a function on `Fin (d k)` that multiplies the pre-activations of layer `k` when `k ≥ 1`
and the input when `k = 0`.

## References

* As defined on the repository page `crown-linear-bounding-propagation.md` in the folder
  `certified-neural-network-verification/` of
  `graph/roadmap/ComputerScience/machine-learning/distribution-shift-and-robustness/`, which
  credits [H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh and L. Daniel, *Efficient neural network
  robustness certification with general activation functions*][zhang2018efficient] (Section 3 and
  Theorem 3.2) (not read; unverified) and [G. Singh, T. Gehr, M. Püschel and M. Vechev, *An abstract
  domain for certifying neural networks*][singh2019abstract] (Section 3) (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.Robustness

open Set

/-- **Neuron-wise affine bounds.** Let $\phi : \mathbb R \to \mathbb R$ be an activation and let
$l$ and $u$ be real numbers, the bounds of the pre-activation of a neuron. Affine bounding
parameters of $\phi$ on $[l, u]$ are real numbers $\underline\alpha$, $\underline\beta$,
$\overline\alpha$ and $\overline\beta$ such that
$\underline\alpha z + \underline\beta \le \phi(z) \le \overline\alpha z + \overline\beta$ for all
$z \in [l, u]$. Bundling the four numbers with the two inequalities is introduced here.

Source: as defined on the repository page `crown-linear-bounding-propagation.md` in the folder
`certified-neural-network-verification/` of
`graph/roadmap/ComputerScience/machine-learning/distribution-shift-and-robustness/`, which
credits [H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh and L. Daniel, *Efficient neural network
robustness certification with general activation functions*][zhang2018efficient] (Section 3 and
Theorem 3.2) (not read; unverified) and [G. Singh, T. Gehr, M. Püschel and M. Vechev, *An abstract
domain for certifying neural networks*][singh2019abstract] (Section 3) (not read; unverified). -/
structure AffineRelaxation (φ : ℝ → ℝ) (l u : ℝ) where
  /-- The lower slope $\underline\alpha$. -/
  lowerSlope : ℝ
  /-- The lower intercept $\underline\beta$. -/
  lowerIntercept : ℝ
  /-- The upper slope $\overline\alpha$. -/
  upperSlope : ℝ
  /-- The upper intercept $\overline\beta$. -/
  upperIntercept : ℝ
  /-- The lower affine function is at most $\phi$ on $[l, u]$. -/
  lower_le : ∀ z ∈ Icc l u, lowerSlope * z + lowerIntercept ≤ φ z
  /-- The upper affine function is at least $\phi$ on $[l, u]$. -/
  le_upper : ∀ z ∈ Icc l u, φ z ≤ upperSlope * z + upperIntercept

/-- **CROWN's relaxation of an unstable ReLU neuron.** Let $l < 0 < u$ be the bounds of the
pre-activation of a neuron with the ReLU activation $z \mapsto \max(z, 0)$, and let
$0 \le \alpha \le 1$. CROWN bounds the ReLU on $[l, u]$ from above by the chord of the triangle,
with slope $\overline\alpha = u / (u - l)$ and intercept $\overline\beta = -u l / (u - l)$, and
from below by the line of slope $\underline\alpha = \alpha$ and intercept $\underline\beta = 0$.
These are affine bounding parameters of the ReLU on $[l, u]$.

Source: as defined on the repository page `crown-linear-bounding-propagation.md` in the folder
`certified-neural-network-verification/` of
`graph/roadmap/ComputerScience/machine-learning/distribution-shift-and-robustness/`, which
credits [H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh and L. Daniel, *Efficient neural network
robustness certification with general activation functions*][zhang2018efficient] (Section 3 and
Theorem 3.2) (not read; unverified) and [G. Singh, T. Gehr, M. Püschel and M. Vechev, *An abstract
domain for certifying neural networks*][singh2019abstract] (Section 3) (not read; unverified). -/
noncomputable def crownReluRelaxation {l u : ℝ} (hl : l < 0) (hu : 0 < u) (α : ℝ)
    (hα : α ∈ Icc (0 : ℝ) 1) : AffineRelaxation (fun z => max z 0) l u where
  lowerSlope := α
  lowerIntercept := 0
  upperSlope := u / (u - l)
  upperIntercept := -(u * l) / (u - l)
  lower_le z _ := by
    rcases le_total 0 z with h | h
    · nlinarith [le_max_left z 0, hα.2]
    · nlinarith [le_max_right z 0, hα.1]
  le_upper z hz := by
    have hD : 0 < u - l := by linarith
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hD]
    rcases le_total 0 z with h | h
    · rw [max_eq_left h]
      nlinarith [hz.2]
    · rw [max_eq_right h]
      nlinarith [hz.1]

/-- **CROWN's lower slope $\mathbf 1_{u > -l}$.** For the bounds $l < 0 < u$ of the pre-activation
of an unstable ReLU neuron, the lower slope $\mathbf 1_{u > -l}$: it is $1$ if $u > -l$ and $0$
otherwise. The conditions $l < 0$ and $0 < u$ are the page's; the formula does not use them.

Source: as defined on the repository page `crown-linear-bounding-propagation.md` in the folder
`certified-neural-network-verification/` of
`graph/roadmap/ComputerScience/machine-learning/distribution-shift-and-robustness/`, which
credits [H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh and L. Daniel, *Efficient neural network
robustness certification with general activation functions*][zhang2018efficient] (Section 3 and
Theorem 3.2) (not read; unverified) and [G. Singh, T. Gehr, M. Püschel and M. Vechev, *An abstract
domain for certifying neural networks*][singh2019abstract] (Section 3) (not read; unverified). -/
noncomputable def crownAdaptiveSlope (l u : ℝ) (_hl : l < 0) (_hu : 0 < u) : ℝ :=
  if -l < u then 1 else 0

/-- **Backward propagation of a linear lower bound.** Let $d_0, d_1, \dots$ be layer widths and
let $L$ be the number of affine layers of a feedforward network: for $k < L$, layer $k$ has a real
$d_{k+1} \times d_k$ weight matrix $W_k$ and a bias $b_k \in \mathbb R^{d_{k+1}}$, the
pre-activations are $z^{(k+1)} = W_k x^{(k)} + b_k$ with $x^{(0)}$ the input and
$x^{(k)} = \phi(z^{(k)})$, entrywise, at the hidden layers $1 \le k \le L - 1$, and the output is
$z^{(L)}$. For every hidden neuron $(k, i)$ let $l^{(k)}_i$ and $u^{(k)}_i$ be bounds of its
pre-activation and let $\underline\alpha^{(k)}_i, \underline\beta^{(k)}_i, \overline\alpha^{(k)}_i,
\overline\beta^{(k)}_i$ be affine bounding parameters of $\phi$ on $[l^{(k)}_i, u^{(k)}_i]$. Let
$c \in \mathbb R^{d_L}$. On the page, the bounds $l^{(k)}_i \le z^{(k)}_i(x) \le u^{(k)}_i$ hold for
every input $x$ of an $\ell_p$-ball $\mathcal B_p(x_0, \varepsilon)$ with $p \ge 1$. Allowing any
real numbers $l^{(k)}_i$ and $u^{(k)}_i$ is introduced here; the setting above is the intended
one.

The lower bound starts from $\underline A^{(L)} = c$ and $\underline d^{(L)} = 0$, so that
$c^\top z^{(L)} = \underline A^{(L)} z^{(L)} + \underline d^{(L)}$. For $k < L$, with
$m = (\underline A^{(k+1)})^\top W_k$ and $\delta = \underline d^{(k+1)} + \underline A^{(k+1)}
\cdot b_k$, the step to layer $k$ gives $\underline A^{(0)} = m$ and $\underline d^{(0)} = \delta$
when $k = 0$, and when $k \ge 1$ it splits $m = m^+ + m^-$ into its nonnegative and nonpositive
entries and replaces the activation of neuron $i$ by its lower affine function where $m_i > 0$ and
by its upper affine function where $m_i < 0$:
$\underline A^{(k)}_i = m^+_i \underline\alpha^{(k)}_i + m^-_i \overline\alpha^{(k)}_i$ and
$\underline d^{(k)} = \delta + \sum_i (m^+_i \underline\beta^{(k)}_i + m^-_i
\overline\beta^{(k)}_i)$. The value at layer $k \le L$ is the pair
$(\underline A^{(k)}, \underline d^{(k)})$, and the pair at layer $0$ gives the affine function
$x \mapsto \underline A^{(0)} \cdot x + \underline d^{(0)}$ of the input. The affine bounding
parameters at layer $0$ and at layers $k \ge L$ play no role, and the value at layers $k > L$ is
$0$. The condition $L \ge 1$ is the page's; the formula does not use it. The layers are numbered
from $0$, so that the weights and the bias the page numbers $\ell$ are those numbered $\ell - 1$
here, a vector of $\mathbb R^n$ is a function from $\{0, \dots, n - 1\}$ to $\mathbb R$, and the
coefficients at every layer are one recursion on $L - k$; this encoding is introduced here.

Source: as defined on the repository page `crown-linear-bounding-propagation.md` in the folder
`certified-neural-network-verification/` of
`graph/roadmap/ComputerScience/machine-learning/distribution-shift-and-robustness/`, which
credits [H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh and L. Daniel, *Efficient neural network
robustness certification with general activation functions*][zhang2018efficient] (Section 3 and
Theorem 3.2) (not read; unverified) and [G. Singh, T. Gehr, M. Püschel and M. Vechev, *An abstract
domain for certifying neural networks*][singh2019abstract] (Section 3) (not read; unverified). -/
noncomputable def crownLowerCoeff {d : ℕ → ℕ} (L : ℕ) (_hL : 1 ≤ L)
    (W : (k : Fin L) → Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (b : (k : Fin L) → Fin (d (k + 1)) → ℝ) {φ : ℝ → ℝ} {l u : (k : ℕ) → Fin (d k) → ℝ}
    (r : (k : ℕ) → (i : Fin (d k)) → AffineRelaxation φ (l k i) (u k i))
    (c : Fin (d L) → ℝ) (k : ℕ) : (Fin (d k) → ℝ) × ℝ :=
  if h : k < L then
    let p := crownLowerCoeff L _hL W b r c (k + 1)
    let m := Matrix.vecMul p.1 (W ⟨k, h⟩)
    let δ := p.2 + dotProduct p.1 (b ⟨k, h⟩)
    if k = 0 then (m, δ)
    else (fun i => max (m i) 0 * (r k i).lowerSlope + min (m i) 0 * (r k i).upperSlope,
      δ + ∑ i, (max (m i) 0 * (r k i).lowerIntercept + min (m i) 0 * (r k i).upperIntercept))
  else if h' : k = L then (fun i => c (Fin.cast (congrArg d h') i), 0)
  else (0, 0)
termination_by L - k

/-- **Backward propagation of a linear upper bound.** In the setting of the lower bound (layer
widths $d_0, d_1, \dots$, $L$ affine layers with weights $W_k$ and biases $b_k$, the activation
$\phi$ at the hidden layers $1 \le k \le L - 1$, affine bounding parameters
$\underline\alpha^{(k)}_i, \underline\beta^{(k)}_i, \overline\alpha^{(k)}_i,
\overline\beta^{(k)}_i$ of $\phi$ on bounds $[l^{(k)}_i, u^{(k)}_i]$ of the pre-activation of
each hidden neuron, and $c \in \mathbb R^{d_L}$, the bounds holding for every input of an
$\ell_p$-ball $\mathcal B_p(x_0, \varepsilon)$ with $p \ge 1$), the upper bound starts from
$\overline A^{(L)} = c$ and $\overline d^{(L)} = 0$. For $k < L$, with
$m = (\overline A^{(k+1)})^\top W_k$ and $\delta = \overline d^{(k+1)} + \overline A^{(k+1)} \cdot
b_k$, the step to layer $k$ gives $\overline A^{(0)} = m$ and $\overline d^{(0)} = \delta$ when
$k = 0$, and when $k \ge 1$ it splits $m = m^+ + m^-$ into its nonnegative and nonpositive entries
and replaces the activation of neuron $i$ by its upper affine function where $m_i > 0$ and by its
lower affine function where $m_i < 0$:
$\overline A^{(k)}_i = m^+_i \overline\alpha^{(k)}_i + m^-_i \underline\alpha^{(k)}_i$ and
$\overline d^{(k)} = \delta + \sum_i (m^+_i \overline\beta^{(k)}_i + m^-_i
\underline\beta^{(k)}_i)$. The value at layer $k \le L$ is the pair
$(\overline A^{(k)}, \overline d^{(k)})$, and the pair at layer $0$ gives the affine function
$x \mapsto \overline A^{(0)} \cdot x + \overline d^{(0)}$ of the input. The affine bounding
parameters at layer $0$ and at layers $k \ge L$ play no role, and the value at layers $k > L$ is
$0$. The condition $L \ge 1$ is the page's; the formula does not use it. The layers are numbered
from $0$, so that the weights and the bias the page numbers $\ell$ are those numbered $\ell - 1$
here, a vector of $\mathbb R^n$ is a function from $\{0, \dots, n - 1\}$ to $\mathbb R$, and the
coefficients at every layer are one recursion on $L - k$; this encoding is introduced here.
Allowing any real numbers $l^{(k)}_i$ and $u^{(k)}_i$ is introduced here; the setting above is the
intended one.

Source: as defined on the repository page `crown-linear-bounding-propagation.md` in the folder
`certified-neural-network-verification/` of
`graph/roadmap/ComputerScience/machine-learning/distribution-shift-and-robustness/`, which
credits [H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh and L. Daniel, *Efficient neural network
robustness certification with general activation functions*][zhang2018efficient] (Section 3 and
Theorem 3.2) (not read; unverified) and [G. Singh, T. Gehr, M. Püschel and M. Vechev, *An abstract
domain for certifying neural networks*][singh2019abstract] (Section 3) (not read; unverified). -/
noncomputable def crownUpperCoeff {d : ℕ → ℕ} (L : ℕ) (_hL : 1 ≤ L)
    (W : (k : Fin L) → Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (b : (k : Fin L) → Fin (d (k + 1)) → ℝ) {φ : ℝ → ℝ} {l u : (k : ℕ) → Fin (d k) → ℝ}
    (r : (k : ℕ) → (i : Fin (d k)) → AffineRelaxation φ (l k i) (u k i))
    (c : Fin (d L) → ℝ) (k : ℕ) : (Fin (d k) → ℝ) × ℝ :=
  if h : k < L then
    let p := crownUpperCoeff L _hL W b r c (k + 1)
    let m := Matrix.vecMul p.1 (W ⟨k, h⟩)
    let δ := p.2 + dotProduct p.1 (b ⟨k, h⟩)
    if k = 0 then (m, δ)
    else (fun i => max (m i) 0 * (r k i).upperSlope + min (m i) 0 * (r k i).lowerSlope,
      δ + ∑ i, (max (m i) 0 * (r k i).upperIntercept + min (m i) 0 * (r k i).lowerIntercept))
  else if h' : k = L then (fun i => c (Fin.cast (congrArg d h') i), 0)
  else (0, 0)
termination_by L - k

attribute [inherit_doc crownLowerCoeff] crownLowerCoeff.eq_1
attribute [inherit_doc crownUpperCoeff] crownUpperCoeff.eq_1

end Cslib.MachineLearning.Robustness
