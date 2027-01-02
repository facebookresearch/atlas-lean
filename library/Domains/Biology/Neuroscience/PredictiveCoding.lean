/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Backpropagation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fixed points of predictive coding and the fixed prediction assumption

A feedforward network has maps $f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer
$\ell$ between Euclidean spaces, differentiable in the input and in the parameters, with forward
pass $\hat v_0 = x$, $\hat v_\ell = f_\ell(\hat v_{\ell-1}; \theta_\ell)$ and output $\hat y = \hat
v_L$ for a depth $L$. Predictive coding relaxes beliefs $v_\ell$ about the layers by gradient
descent on summed squared prediction errors and updates the parameters from the relaxed errors. This
file proves:

* Strict predictive coding, with errors $\epsilon_\ell = f_\ell(v_{\ell-1}; \theta_\ell) - v_\ell$,
  the input and the label clamped and the squared loss, descends the free energy $F = \tfrac12
  \sum_\ell \lVert \epsilon_\ell \rVert^2$: its inference and learning updates are $-\partial
  F/\partial v_\ell$ and $-\partial F/\partial \theta_\ell$.
* At a strict fixed point the errors satisfy the backward recursion $\epsilon_\ell = (\partial
  f_{\ell+1}(v_\ell; \theta_{\ell+1})/\partial v_\ell)^* \epsilon_{\ell+1}$ with Jacobians at the
  beliefs, the last hidden error is the gradient of the loss of $f_L(v_{L-1}; \theta_L)$, and the
  beliefs equal the forward pass exactly when the hidden errors vanish. At a fixed point whose
  beliefs are the forward pass, the backpropagated errors and the parameter gradients of every
  hidden layer vanish, and the output-layer update is the negative gradient. On a two-layer linear
  network with $a = x = y = 1$ and $b = 0$ the forward pass is such a fixed point, strict predictive
  coding and backpropagation both give $(da, db) = (0, 1)$, and $\partial \mathcal L/\partial
  b = -1$, so the two rules agree away from critical points of the loss.
* Under the fixed prediction assumption, with errors $\hat v_\ell - v_\ell$ and the output error
  $\nabla \mathcal L(\hat y)$ of a loss differentiable at $\hat y$ held fixed, every fixed point of
  inference has errors equal to the backpropagated errors $\delta_\ell = \partial \mathcal
  L/\partial \hat v_\ell$, and its learning updates are the negative gradients $-\partial \mathcal
  L/\partial \theta_\ell$.
* With symmetric (self-adjoint) linear maps $P_\ell$ on the hidden layers, for instance precision
  matrices, and errors $P_\ell(\hat v_\ell - v_\ell)$, the same holds at every fixed point, whatever
  the $P_\ell$; with an output precision $P_L$ and output error $P_L(\hat y - y)$, the learning
  updates are $-(\partial \hat y/\partial \theta_\ell)^* P_L (\hat y - y)$.

## Conventions

* Layers carry the page's numbers, so the map into layer $\ell$ is $f_\ell$ with parameters
  $\theta_\ell$; the underlying network numbers its maps from $0$, its map $k$ being $f_{k+1}$.
* Errors are column vectors: the page's row vector times a Jacobian, $\epsilon\, J$, is the adjoint
  $J^* \epsilon$ here, and its precision-weighted errors $(\hat v_\ell - v_\ell) P_\ell$ are
  $P_\ell(\hat v_\ell - v_\ell)$ for symmetric $P_\ell$.
* Derivatives are Fréchet derivatives, and gradients are taken in the Euclidean inner product.
* Statements about layer $k + 1$ of a network of depth $L$ write $L = k + 1 + m$.
-/

public section

open InnerProductSpace ContinuousLinearMap
open Cslib.MachineLearning.Backpropagation
open scoped Gradient

namespace Domains.Biology.Neuroscience.PredictiveCoding

/-- **Network with differentiable layers.** Given layer widths $d : \mathbb N \to \mathbb N$ and
parameter dimensions $p : \mathbb N \to \mathbb N$, a network with differentiable layers is a
parametrized feedforward network, with layer maps $g_k : \mathbb R^{p(k)} \times \mathbb R^{d(k)}
\to \mathbb R^{d(k+1)}$ for $k \in \mathbb N$ (all spaces Euclidean), such that $g_k(\theta,
\cdot\,)$ is differentiable for every $\theta$ and $g_k(\cdot\,, x)$ is differentiable for every
$x$. The page's network is given by differentiable maps $f_\ell(\,\cdot\,; \theta_\ell) =
g_{\ell-1}(\theta_\ell, \cdot\,)$ from layer $\ell - 1$ to layer $\ell$; here differentiability is
required in the input and in the parameters separately.

Source: as defined on the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which credits [R. Rosenbaum, *On the relationship between predictive coding and backpropagation*
(Eqs (1)–(12) and the sections on strict predictive coding, the fixed prediction assumption, and
precision matrices in hidden layers)][rosenbaum2022relationship] (not read; unverified). -/
structure DifferentiablePNet (d p : ℕ → ℕ) extends PNet d p where
  /-- Each layer map is differentiable in its input, for every value of its parameters. -/
  differentiable_layer : ∀ (k : ℕ) (t : EuclideanSpace ℝ (Fin (p k))),
    Differentiable ℝ (layer k t)
  /-- Each layer map is differentiable in its parameters, for every input. -/
  differentiable_param : ∀ (k : ℕ) (w : EuclideanSpace ℝ (Fin (d k))),
    Differentiable ℝ fun t => layer k t w

section Network

variable {d p : ℕ → ℕ} (P : DifferentiablePNet d p) (θ : (k : ℕ) → EuclideanSpace ℝ (Fin (p k)))

/-- **Prediction errors of strict predictive coding.** Let a feedforward network have maps
$f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer $\ell$ ($\ell \ge 1$) between
Euclidean spaces, with parameters $\theta_\ell$ in Euclidean spaces, each map differentiable in its
input and in its parameters. For beliefs $v_\ell$ about the layers, the prediction error of layer
$\ell \ge 1$ is $\epsilon_\ell = f_\ell(v_{\ell-1}; \theta_\ell) - v_\ell$, and $\epsilon_0 = 0$. In
strict predictive coding of depth $L$ the input and output beliefs are clamped, $v_0 = x$ and $v_L =
y$ for an input $x$ and a label $y$, so the output error is $\epsilon_L = f_L(v_{L-1}; \theta_L) -
y$, the error of the squared loss $\tfrac12 \lVert \hat y - y \rVert^2$. The definition takes
beliefs for every layer and clamps nothing; the statements below clamp $v_0$ and $v_L$.

Source: as defined on the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which credits [R. Rosenbaum, *On the relationship between predictive coding and backpropagation*
(Eqs (1)–(12) and the sections on strict predictive coding, the fixed prediction assumption, and
precision matrices in hidden layers)][rosenbaum2022relationship] (not read; unverified). -/
noncomputable def strictError (v : (k : ℕ) → EuclideanSpace ℝ (Fin (d k))) :
    (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ))
  | 0 => 0
  | k + 1 => P.layer k (θ k) (v k) - v (k + 1)

theorem strictError_succ (v : (k : ℕ) → EuclideanSpace ℝ (Fin (d k))) (k : ℕ) :
    strictError P θ v (k + 1) = P.layer k (θ k) (v k) - v (k + 1) := by
  rw [strictError]

/-- **Inference update of strict predictive coding.** Let a feedforward network have maps
$f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer $\ell$ ($\ell \ge 1$) between
Euclidean spaces, with parameters $\theta_\ell$ in Euclidean spaces, each map differentiable in its
input and in its parameters. For beliefs $v_\ell$ with prediction errors $\epsilon_\ell =
f_\ell(v_{\ell-1}; \theta_\ell) - v_\ell$, the inference update of layer $\ell$ is

$$dv_\ell = \epsilon_\ell -
\Big(\frac{\partial f_{\ell+1}(v_\ell; \theta_{\ell+1})}{\partial v_\ell}\Big)^{*}
\epsilon_{\ell+1},$$

where the derivative is the Fréchet derivative and $^*$ is its adjoint. The page writes errors as
row vectors with Jacobians acting on the right; here errors are column vectors, so the Jacobian acts
through its adjoint. Inference is the gradient descent $v_\ell \leftarrow v_\ell + \eta\, dv_\ell$
for $\ell = 1, \dots, L - 1$, and a fixed point of it is a family of beliefs with $dv_\ell = 0$ for
these $\ell$. The definition gives $dv_\ell$ for every $\ell$.

Source: as defined on the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which credits [R. Rosenbaum, *On the relationship between predictive coding and backpropagation*
(Eqs (1)–(12) and the sections on strict predictive coding, the fixed prediction assumption, and
precision matrices in hidden layers)][rosenbaum2022relationship] (not read; unverified). -/
noncomputable def strictInference (v : (k : ℕ) → EuclideanSpace ℝ (Fin (d k))) (ℓ : ℕ) :
    EuclideanSpace ℝ (Fin (d ℓ)) :=
  strictError P θ v ℓ - adjoint (fderiv ℝ (P.layer ℓ (θ ℓ)) (v ℓ)) (strictError P θ v (ℓ + 1))

/-- **Learning update of strict predictive coding.** Let a feedforward network have maps
$f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer $\ell$ ($\ell \ge 1$) between
Euclidean spaces, with parameters $\theta_\ell$ in Euclidean spaces, each map differentiable in its
input and in its parameters. For beliefs $v_\ell$ with prediction errors $\epsilon_\ell =
f_\ell(v_{\ell-1}; \theta_\ell) - v_\ell$ and $k \ge 0$, the update of the parameters of the map
into layer $k + 1$ is

$$d\theta_{k+1} = -\Big(\frac{\partial f_{k+1}(v_k; \theta_{k+1})}{\partial \theta_{k+1}}\Big)^{*}
\epsilon_{k+1},$$

where the derivative is the Fréchet derivative in the parameters and $^*$ is its adjoint, the
column-vector form of the page's $-\epsilon_{k+1}\, \partial f_{k+1}/\partial \theta_{k+1}$.

Source: as defined on the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which credits [R. Rosenbaum, *On the relationship between predictive coding and backpropagation*
(Eqs (1)–(12) and the sections on strict predictive coding, the fixed prediction assumption, and
precision matrices in hidden layers)][rosenbaum2022relationship] (not read; unverified). -/
noncomputable def strictParamUpdate (v : (k : ℕ) → EuclideanSpace ℝ (Fin (d k))) (k : ℕ) :
    EuclideanSpace ℝ (Fin (p k)) :=
  -adjoint (fderiv ℝ (fun t => P.layer k t (v k)) (θ k)) (strictError P θ v (k + 1))

/-- **Free energy of strict predictive coding.** Let a feedforward network have maps
$f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer $\ell$ ($\ell \ge 1$) between
Euclidean spaces, with parameters $\theta_\ell$ in Euclidean spaces, each map differentiable in its
input and in its parameters. For beliefs $v_\ell$ with prediction errors $\epsilon_\ell =
f_\ell(v_{\ell-1}; \theta_\ell) - v_\ell$ and a depth $L$, the free energy is $F = \tfrac12
\sum_{\ell=1}^{L} \lVert \epsilon_\ell \rVert^2$.

Source: as defined on the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which credits [R. Rosenbaum, *On the relationship between predictive coding and backpropagation*
(Eqs (1)–(12) and the sections on strict predictive coding, the fixed prediction assumption, and
precision matrices in hidden layers)][rosenbaum2022relationship] (not read; unverified). -/
noncomputable def freeEnergy (L : ℕ) (v : (k : ℕ) → EuclideanSpace ℝ (Fin (d k))) : ℝ :=
  (∑ ℓ ∈ Finset.Icc 1 L, ‖strictError P θ v ℓ‖ ^ 2) / 2

/-- **Prediction errors under the fixed prediction assumption.** Let a feedforward network have maps
$f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer $\ell$ ($\ell \ge 1$) between
Euclidean spaces, with parameters $\theta_\ell$ in Euclidean spaces, each map differentiable in its
input and in its parameters. For an input $x$ let $\hat v_0 = x$ and $\hat v_\ell = f_\ell(\hat
v_{\ell-1}; \theta_\ell)$ be the forward pass. For a depth $L$, an output error $g$ in layer $L$,
linear maps $P_\ell$ on the layers and beliefs $v_\ell$, the errors are $\tilde\epsilon_\ell =
P_\ell(\hat v_\ell - v_\ell)$ for $\ell \ne L$ and $\tilde\epsilon_L = g$. With every $P_\ell$ the
identity and $g = \partial \mathcal L(\hat v_L, y)/\partial \hat v_L$, the gradient at the output of
a loss $\mathcal L$ with label $y$, these are the page's fixed-prediction errors $\epsilon_\ell =
\hat v_\ell - v_\ell$, with $\epsilon_L$ held fixed; with symmetric precision matrices $P_\ell$ they
are its precision-weighted errors $(\hat v_\ell - v_\ell) P_\ell$, written as column vectors. The
definition takes any linear maps $P_\ell$ and any output error $g$.

Source: as defined on the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which credits [R. Rosenbaum, *On the relationship between predictive coding and backpropagation*
(Eqs (1)–(12) and the sections on strict predictive coding, the fixed prediction assumption, and
precision matrices in hidden layers)][rosenbaum2022relationship] (not read; unverified). -/
noncomputable def fpaError (x : EuclideanSpace ℝ (Fin (d 0))) (L : ℕ)
    (g : EuclideanSpace ℝ (Fin (d L)))
    (prec : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (d ℓ)))
    (v : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ))) (ℓ : ℕ) : EuclideanSpace ℝ (Fin (d ℓ)) :=
  if h : ℓ = L then h ▸ g else prec ℓ ((P.net θ).forward ℓ x - v ℓ)

theorem fpaError_self (x : EuclideanSpace ℝ (Fin (d 0))) (L : ℕ)
    (g : EuclideanSpace ℝ (Fin (d L)))
    (prec : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (d ℓ)))
    (v : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ))) :
    fpaError P θ x L g prec v L = g := by
  simp [fpaError]

theorem fpaError_of_ne (x : EuclideanSpace ℝ (Fin (d 0))) (L : ℕ)
    (g : EuclideanSpace ℝ (Fin (d L)))
    (prec : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (d ℓ)))
    (v : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ))) {ℓ : ℕ} (h : ℓ ≠ L) :
    fpaError P θ x L g prec v ℓ = prec ℓ ((P.net θ).forward ℓ x - v ℓ) := by
  simp [fpaError, h]

/-- **Inference update under the fixed prediction assumption.** Let a feedforward network have maps
$f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer $\ell$ ($\ell \ge 1$) between
Euclidean spaces, with parameters $\theta_\ell$ in Euclidean spaces, each map differentiable in its
input and in its parameters. For an input $x$ with forward pass $\hat v_\ell$ and the errors
$\tilde\epsilon_\ell$ (with a depth $L$, an output error $g$ and linear maps $P_\ell$ on the
layers), the inference update of layer $\ell$ is

$$dv_\ell = \tilde\epsilon_\ell - \Big(\frac{\partial f_{\ell+1}(\hat v_\ell;
\theta_{\ell+1})}{\partial \hat v_\ell}\Big)^{*} \tilde\epsilon_{\ell+1},$$

with the Jacobian, the Fréchet derivative, taken at the forward pass and $^*$ its adjoint. A fixed
point is a family of beliefs with $dv_\ell = 0$ for $\ell = 1, \dots, L - 1$. The definition gives
$dv_\ell$ for every $\ell$.

Source: as defined on the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which credits [R. Rosenbaum, *On the relationship between predictive coding and backpropagation*
(Eqs (1)–(12) and the sections on strict predictive coding, the fixed prediction assumption, and
precision matrices in hidden layers)][rosenbaum2022relationship] (not read; unverified). -/
noncomputable def fpaInference (x : EuclideanSpace ℝ (Fin (d 0))) (L : ℕ)
    (g : EuclideanSpace ℝ (Fin (d L)))
    (prec : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (d ℓ)))
    (v : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ))) (ℓ : ℕ) : EuclideanSpace ℝ (Fin (d ℓ)) :=
  fpaError P θ x L g prec v ℓ -
    adjoint (fderiv ℝ ((P.net θ).layer ℓ) ((P.net θ).forward ℓ x))
      (fpaError P θ x L g prec v (ℓ + 1))

/-- **Learning update under the fixed prediction assumption.** Let a feedforward network have maps
$f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer $\ell$ ($\ell \ge 1$) between
Euclidean spaces, with parameters $\theta_\ell$ in Euclidean spaces, each map differentiable in its
input and in its parameters. For an input $x$ with forward pass $\hat v_\ell$ and the errors
$\tilde\epsilon_\ell$ (with a depth $L$, an output error $g$ and linear maps $P_\ell$ on the layers)
and $k \ge 0$, the update of the parameters of the map into layer $k + 1$ is

$$d\theta_{k+1} = -\Big(\frac{\partial f_{k+1}(\hat v_k; \theta_{k+1})}{\partial
\theta_{k+1}}\Big)^{*} \tilde\epsilon_{k+1},$$

with the parameter derivative, the Fréchet derivative, taken at the forward pass and $^*$ its
adjoint.

Source: as defined on the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which credits [R. Rosenbaum, *On the relationship between predictive coding and backpropagation*
(Eqs (1)–(12) and the sections on strict predictive coding, the fixed prediction assumption, and
precision matrices in hidden layers)][rosenbaum2022relationship] (not read; unverified). -/
noncomputable def fpaParamUpdate (x : EuclideanSpace ℝ (Fin (d 0))) (L : ℕ)
    (g : EuclideanSpace ℝ (Fin (d L)))
    (prec : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (d ℓ)))
    (v : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ))) (k : ℕ) : EuclideanSpace ℝ (Fin (p k)) :=
  -adjoint (fderiv ℝ (fun t => P.layer k t ((P.net θ).forward k x)) (θ k))
    (fpaError P θ x L g prec v (k + 1))

omit P θ in
-- The derivative of the squared distance `‖w - y‖² / 2` at `z` is `⟪z - y, ·⟫`.
private theorem hasFDerivAt_half_sq {n : ℕ} (y z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => ‖w - y‖ ^ 2 / 2) (innerSL ℝ (z - y)) z := by
  have h := (((hasFDerivAt_id z).sub_const y).norm_sq).const_mul (1 / 2 : ℝ)
  convert h using 1
  · funext w
    simp only [id]
    ring
  · ext w
    simp [innerSL_apply_apply]

omit P θ in
private theorem gradient_half_sq {n : ℕ} (y z : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun w : EuclideanSpace ℝ (Fin n) => ‖w - y‖ ^ 2 / 2) z = z - y := by
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  convert hasFDerivAt_half_sq y z using 1
  exact ContinuousLinearMap.ext fun w => by rw [toDual_apply_apply, innerSL_apply_apply]

omit P θ in
-- A backward pass sends `0` to `0`.
private theorem backward_zero (N : Net d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ∀ n, N.backward x n 0 = 0
  | 0 => rfl
  | n + 1 => by
      simp only [Net.backward, map_zero]
      exact backward_zero N x n

omit P θ in
-- A family of vectors obeying the backward recursion from layer `k + 1` to layer `k + 1 + m` is
-- the backward pass of its top vector.
private theorem eq_backward_of_recursion (N : Net d) (x : EuclideanSpace ℝ (Fin (d 0))) (k : ℕ)
    (e : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ))) : ∀ m,
    (∀ ℓ, k + 1 ≤ ℓ → ℓ < k + 1 + m →
      e ℓ = adjoint (fderiv ℝ (N.layer ℓ) (N.forward ℓ x)) (e (ℓ + 1))) →
    e (k + 1) = (N.shift (k + 1)).backward (N.forward (k + 1) x) m (e (k + 1 + m))
  | 0, _ => rfl
  | m + 1, h => by
      rw [eq_backward_of_recursion N x k e m fun ℓ h1 h2 => h ℓ h1 (by omega)]
      change _ = (N.shift (k + 1)).backward _ m (adjoint (fderiv ℝ (N.layer (k + 1 + m))
        ((N.shift (k + 1)).forward m (N.forward (k + 1) x))) (e (k + 1 + (m + 1))))
      rw [← Net.forward_add]
      exact congrArg _ (h (k + 1 + m) (by omega) (by omega))

-- The fixed-prediction errors at a fixed point are the backward pass of the output error, and
-- the parameter updates apply the adjoint parameter derivatives to it.
private theorem fpa_core (x : EuclideanSpace ℝ (Fin (d 0))) (k m : ℕ)
    (g : EuclideanSpace ℝ (Fin (d (k + 1 + m))))
    (prec : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (d ℓ)))
    (v : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ)))
    (hfix : ∀ ℓ, 1 ≤ ℓ → ℓ < k + 1 + m → fpaInference P θ x (k + 1 + m) g prec v ℓ = 0) :
    fpaError P θ x (k + 1 + m) g prec v (k + 1) =
        ((P.net θ).shift (k + 1)).backward ((P.net θ).forward (k + 1) x) m g ∧
      fpaParamUpdate P θ x (k + 1 + m) g prec v k =
        -adjoint (fderiv ℝ (fun t => P.layer k t ((P.net θ).forward k x)) (θ k))
          (((P.net θ).shift (k + 1)).backward ((P.net θ).forward (k + 1) x) m g) := by
  have h := eq_backward_of_recursion (P.net θ) x k (fpaError P θ x (k + 1 + m) g prec v) m
    fun ℓ h1 h2 => sub_eq_zero.1 (hfix ℓ (by omega) h2)
  rw [fpaError_self] at h
  exact ⟨h, by rw [fpaParamUpdate, h]⟩

/-- **Strict predictive coding descends the free energy.** Let a feedforward network have maps
$f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer $\ell$ ($\ell \ge 1$) between
Euclidean spaces, with parameters $\theta_\ell$ in Euclidean spaces, each map differentiable in its
input and in its parameters. For beliefs $v_\ell$, a depth $L$ and the free energy $F = \tfrac12
\sum_{\ell=1}^{L} \lVert f_\ell(v_{\ell-1}; \theta_\ell) - v_\ell \rVert^2$:
1. for $1 \le \ell \le L - 1$, the inference update is $dv_\ell = -\partial F/\partial v_\ell$, the
   negative gradient of $F$ as a function of $v_\ell$ alone;
2. for $0 \le k \le L - 1$, the learning update is $d\theta_{k+1} = -\partial F/\partial
   \theta_{k+1}$.

Source: Derived here from the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which credits [R. Rosenbaum, *On the relationship between predictive coding and backpropagation*
(Eqs (1)–(12) and the sections on strict predictive coding, the fixed prediction assumption, and
precision matrices in hidden layers)][rosenbaum2022relationship] (not read; unverified). -/
theorem strict_updates_eq_neg_gradient (L : ℕ) (v : (k : ℕ) → EuclideanSpace ℝ (Fin (d k))) :
    (∀ ℓ, 1 ≤ ℓ → ℓ < L →
      strictInference P θ v ℓ = -∇ (fun u => freeEnergy P θ L (Function.update v ℓ u)) (v ℓ)) ∧
    (∀ k, k < L →
      strictParamUpdate P θ v k =
        -∇ (fun t => freeEnergy P (Function.update θ k t) L v) (θ k)) := by
  refine ⟨fun ℓ h1 h2 => ?_, fun k hk => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
    have hf := (P.differentiable_layer (j + 1) (θ (j + 1))).differentiableAt (x := v (j + 1))
    set S := ((Finset.Icc 1 L).erase (j + 1)).erase (j + 1 + 1)
    set C := ∑ i ∈ S, ‖strictError P θ v i‖ ^ 2
    have hmem1 : j + 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.2 ⟨h1, h2.le⟩
    have hmem2 : j + 1 + 1 ∈ (Finset.Icc 1 L).erase (j + 1) :=
      Finset.mem_erase.2 ⟨by omega, Finset.mem_Icc.2 ⟨by omega, h2⟩⟩
    have hF : (fun u => freeEnergy P θ L (Function.update v (j + 1) u)) = fun u =>
        C / 2 + (‖u - P.layer j (θ j) (v j)‖ ^ 2 / 2 +
          ‖P.layer (j + 1) (θ (j + 1)) u - v (j + 1 + 1)‖ ^ 2 / 2) := by
      funext u
      rw [freeEnergy, ← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
      have hrest : ∑ i ∈ S, ‖strictError P θ (Function.update v (j + 1) u) i‖ ^ 2 = C := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi1 : i ≠ j + 1 + 1 := Finset.ne_of_mem_erase hi
        have hi2 : i ≠ j + 1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        have hi3 : 1 ≤ i := (Finset.mem_Icc.1 (Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase hi))).1
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [strictError_succ, strictError_succ, Function.update_of_ne (by omega),
          Function.update_of_ne hi2]
      rw [hrest, strictError_succ, strictError_succ, Function.update_of_ne (by omega),
        Function.update_self, Function.update_of_ne (show j + 1 + 1 ≠ j + 1 by omega),
        norm_sub_rev (P.layer j (θ j) (v j))]
      ring
    have hd : HasFDerivAt (fun u => freeEnergy P θ L (Function.update v (j + 1) u))
        (innerSL ℝ (v (j + 1) - P.layer j (θ j) (v j)) +
          (innerSL ℝ (P.layer (j + 1) (θ (j + 1)) (v (j + 1)) - v (j + 1 + 1))).comp
            (fderiv ℝ (P.layer (j + 1) (θ (j + 1))) (v (j + 1)))) (v (j + 1)) := by
      rw [hF]
      have ha := hasFDerivAt_half_sq (P.layer j (θ j) (v j)) (v (j + 1))
      have hb := (hasFDerivAt_half_sq (v (j + 1 + 1)) _).comp (v (j + 1)) hf.hasFDerivAt
      have h := (hasFDerivAt_const (C / 2) (v (j + 1))).add (ha.add hb)
      rw [zero_add] at h
      exact h
    have hG : HasGradientAt (fun u => freeEnergy P θ L (Function.update v (j + 1) u))
        ((v (j + 1) - P.layer j (θ j) (v j)) +
          adjoint (fderiv ℝ (P.layer (j + 1) (θ (j + 1))) (v (j + 1)))
            (P.layer (j + 1) (θ (j + 1)) (v (j + 1)) - v (j + 1 + 1))) (v (j + 1)) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hd using 1
      refine ContinuousLinearMap.ext fun w => ?_
      rw [toDual_apply_apply, inner_add_left, adjoint_inner_left, add_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply]
    rw [hG.gradient, strictInference, strictError_succ, strictError_succ]
    abel
  · have hg := (P.differentiable_param k (v k)).differentiableAt (x := θ k)
    set S := (Finset.Icc 1 L).erase (k + 1)
    set C := ∑ i ∈ S, ‖strictError P θ v i‖ ^ 2
    have hmem : k + 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.2 ⟨by omega, hk⟩
    have hF : (fun t => freeEnergy P (Function.update θ k t) L v) = fun t =>
        C / 2 + ‖P.layer k t (v k) - v (k + 1)‖ ^ 2 / 2 := by
      funext t
      rw [freeEnergy, ← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ i ∈ S, ‖strictError P (Function.update θ k t) v i‖ ^ 2 = C := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi1 : i ≠ k + 1 := Finset.ne_of_mem_erase hi
        have hi3 : 1 ≤ i := (Finset.mem_Icc.1 (Finset.mem_of_mem_erase hi)).1
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [strictError_succ, strictError_succ, Function.update_of_ne (by omega)]
      rw [hrest, strictError_succ, Function.update_self]
      ring
    have hd : HasFDerivAt (fun t => freeEnergy P (Function.update θ k t) L v)
        ((innerSL ℝ (P.layer k (θ k) (v k) - v (k + 1))).comp
          (fderiv ℝ (fun t => P.layer k t (v k)) (θ k))) (θ k) := by
      rw [hF]
      have hb := (hasFDerivAt_half_sq (v (k + 1)) _).comp (θ k) hg.hasFDerivAt
      have h := (hasFDerivAt_const (C / 2) (θ k)).add hb
      rw [zero_add] at h
      exact h
    have hG : HasGradientAt (fun t => freeEnergy P (Function.update θ k t) L v)
        (adjoint (fderiv ℝ (fun t => P.layer k t (v k)) (θ k))
          (P.layer k (θ k) (v k) - v (k + 1))) (θ k) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hd using 1
      refine ContinuousLinearMap.ext fun w => ?_
      rw [toDual_apply_apply, adjoint_inner_left, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply]
    rw [hG.gradient, strictParamUpdate, strictError_succ]

/-- **Fixed points of strict predictive coding.** Let a feedforward network have maps
$f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer $\ell$ ($\ell \ge 1$) between
Euclidean spaces, with parameters $\theta_\ell$ in Euclidean spaces, each map differentiable in its
input and in its parameters. Fix a depth $n + 1$, an input $x$, a label $y$ and beliefs $v_\ell$
with $v_0 = x$ and $v_{n+1} = y$, with prediction errors $\epsilon_\ell = f_\ell(v_{\ell-1};
\theta_\ell) - v_\ell$, and suppose that $v$ is a fixed point of the inference dynamics: the
inference update $dv_\ell = \epsilon_\ell - (\partial f_{\ell+1}(v_\ell; \theta_{\ell+1})/\partial
v_\ell)^* \epsilon_{\ell+1}$ vanishes for $\ell = 1, \dots, n$, with $^*$ the adjoint of the Fréchet
derivative. Then:
1. $\epsilon_\ell = (\partial f_{\ell+1}(v_\ell; \theta_{\ell+1})/\partial v_\ell)^*
   \epsilon_{\ell+1}$ for $\ell = 1, \dots, n$;
2. if $n \ge 1$, then $\epsilon_n$ is the gradient at $v_n$ of $u \mapsto \tfrac12 \lVert f_{n+1}(u;
   \theta_{n+1}) - y \rVert^2$, that is, $\epsilon^*_{L-1} = \partial \mathcal L(\tilde v^*_L,
   y)/\partial v^*_{L-1}$ for the squared loss, with $L = n + 1$ and $\tilde v^*_L = f_L(v^*_{L-1};
   \theta_L)$;
3. the beliefs equal the forward pass, $v_\ell = \hat v_\ell$ for $\ell \le n$ where $\hat v_0 = x$
   and $\hat v_\ell = f_\ell(\hat v_{\ell-1}; \theta_\ell)$, exactly when the hidden errors
   $\epsilon_1, \dots, \epsilon_n$ vanish.

Source: Derived here from the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which credits [R. Rosenbaum, *On the relationship between predictive coding and backpropagation*
(Eqs (1)–(12) and the sections on strict predictive coding, the fixed prediction assumption, and
precision matrices in hidden layers)][rosenbaum2022relationship] (not read; unverified). -/
theorem strict_fixedPoint (n : ℕ) (x : EuclideanSpace ℝ (Fin (d 0)))
    (y : EuclideanSpace ℝ (Fin (d (n + 1)))) (v : (k : ℕ) → EuclideanSpace ℝ (Fin (d k)))
    (hx : v 0 = x) (hy : v (n + 1) = y)
    (hfix : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → strictInference P θ v ℓ = 0) :
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → strictError P θ v ℓ =
      adjoint (fderiv ℝ (P.layer ℓ (θ ℓ)) (v ℓ)) (strictError P θ v (ℓ + 1))) ∧
    (1 ≤ n →
      strictError P θ v n = ∇ (fun u => ‖P.layer n (θ n) u - y‖ ^ 2 / 2) (v n)) ∧
    ((∀ ℓ, ℓ ≤ n → v ℓ = (P.net θ).forward ℓ x) ↔
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → strictError P θ v ℓ = 0) := by
  have hrec : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → strictError P θ v ℓ =
      adjoint (fderiv ℝ (P.layer ℓ (θ ℓ)) (v ℓ)) (strictError P θ v (ℓ + 1)) :=
    fun ℓ h1 h2 => sub_eq_zero.1 (hfix ℓ h1 h2)
  refine ⟨hrec, fun hn => ?_, ⟨fun hv ℓ h1 h2 => ?_, fun he => ?_⟩⟩
  · rw [hrec n hn le_rfl, strictError_succ, hy]
    have hcomp : (fun u => ‖P.layer n (θ n) u - y‖ ^ 2 / 2) =
        (fun w => ‖w - y‖ ^ 2 / 2) ∘ P.layer n (θ n) := rfl
    rw [hcomp, MetaMathlibExt.gradient_comp (hasFDerivAt_half_sq y _).differentiableAt
      (P.differentiable_layer n (θ n)).differentiableAt, gradient_half_sq]
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    rw [strictError_succ, hv k (by omega), hv (k + 1) h2]
    exact sub_self _
  · intro ℓ hℓ
    induction ℓ with
    | zero => exact hx
    | succ k ih =>
      have h := he (k + 1) (by omega) hℓ
      rw [strictError_succ, sub_eq_zero] at h
      rw [← h, ih (by omega)]
      rfl

/-- **At forward-pass fixed points the hidden gradients vanish.** Let a feedforward network have
maps $f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer $\ell$ ($\ell \ge 1$) between
Euclidean spaces, with parameters $\theta_\ell$ in Euclidean spaces, each map differentiable in its
input and in its parameters. Let the depth be $L = k + m + 2$, let $x$ be an input with forward pass
$\hat v_0 = x$, $\hat v_\ell = f_\ell(\hat v_{\ell-1}; \theta_\ell)$, let $y$ be a label and
$\mathcal L(\hat y) = \tfrac12 \lVert \hat y - y \rVert^2$ the squared loss, and let the beliefs
$v_\ell$ equal the forward pass for $\ell < L$, with $v_L = y$, and form a fixed point of strict
predictive coding: $dv_\ell = \epsilon_\ell - (\partial f_{\ell+1}(v_\ell; \theta_{\ell+1})/\partial
v_\ell)^* \epsilon_{\ell+1} = 0$ for $1 \le \ell \le L - 1$, where $\epsilon_\ell =
f_\ell(v_{\ell-1}; \theta_\ell) - v_\ell$ and $^*$ is the adjoint of the Fréchet derivative. Then
for the hidden layer $\ell = k + 1 \le L - 1$:
1. the backpropagated error $\delta_\ell = \partial \mathcal L/\partial \hat v_\ell$, the backward
   pass of $\nabla \mathcal L(\hat v_L)$ through the maps $f_L, \dots, f_{\ell+1}$ at the forward
   pass, is $0$;
2. the gradient $\partial \mathcal L/\partial \theta_{k+1}$ of the loss of the forward pass as a
   function of $\theta_{k+1}$ is $0$;
3. the output-layer learning update is $d\theta_L = -(\partial f_L(\hat v_{L-1}; \theta_L)/\partial
   \theta_L)^* \epsilon_L = -\partial \mathcal L/\partial \theta_L$.

Source: Derived here from the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which credits [R. Rosenbaum, *On the relationship between predictive coding and backpropagation*
(Eqs (1)–(12) and the sections on strict predictive coding, the fixed prediction assumption, and
precision matrices in hidden layers)][rosenbaum2022relationship] (not read; unverified). -/
theorem strict_backward_eq_zero (x : EuclideanSpace ℝ (Fin (d 0))) (k m : ℕ)
    (y : EuclideanSpace ℝ (Fin (d (k + 1 + (m + 1)))))
    (v : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ))) (hy : v (k + 1 + (m + 1)) = y)
    (hfix : ∀ ℓ, 1 ≤ ℓ → ℓ < k + 1 + (m + 1) → strictInference P θ v ℓ = 0)
    (hfwd : ∀ ℓ, ℓ < k + 1 + (m + 1) → v ℓ = (P.net θ).forward ℓ x) :
    ((P.net θ).shift (k + 1)).backward ((P.net θ).forward (k + 1) x) (m + 1)
        (∇ (fun z => ‖z - y‖ ^ 2 / 2) ((P.net θ).forward (k + 1 + (m + 1)) x)) = 0 ∧
      ∇ (fun t => ‖(P.net (Function.update θ k t)).forward (k + 1 + (m + 1)) x - y‖ ^ 2 / 2)
          (θ k) = 0 ∧
      strictParamUpdate P θ v (k + 1 + m) = -∇ (fun t =>
          ‖(P.net (Function.update θ (k + 1 + m) t)).forward (k + 1 + (m + 1)) x - y‖ ^ 2 / 2)
          (θ (k + 1 + m)) := by
  have hy' : v (k + 1 + m + 1) = y := hy
  have hlast : adjoint (fderiv ℝ ((P.net θ).layer (k + 1 + m)) ((P.net θ).forward (k + 1 + m) x))
      (∇ (fun z => ‖z - y‖ ^ 2 / 2) ((P.net θ).forward (k + 1 + (m + 1)) x)) = 0 := by
    have hε : ∀ ℓ, 1 ≤ ℓ → ℓ < k + 1 + (m + 1) → strictError P θ v ℓ = 0 := by
      intro ℓ h1 h2
      obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
      rw [strictError_succ, hfwd j (by omega), hfwd (j + 1) h2]
      exact sub_self _
    have h := sub_eq_zero.1 (hfix (k + 1 + m) (by omega) (by omega))
    rw [hε (k + 1 + m) (by omega) (by omega), strictError_succ,
      hfwd (k + 1 + m) (by omega), hy'] at h
    rw [gradient_half_sq]
    exact h.symm
  have hδ : ((P.net θ).shift (k + 1)).backward ((P.net θ).forward (k + 1) x) (m + 1)
      (∇ (fun z => ‖z - y‖ ^ 2 / 2) ((P.net θ).forward (k + 1 + (m + 1)) x)) = 0 := by
    have h2 : adjoint (fderiv ℝ (((P.net θ).shift (k + 1)).layer m)
        (((P.net θ).shift (k + 1)).forward m ((P.net θ).forward (k + 1) x)))
        (∇ (fun z => ‖z - y‖ ^ 2 / 2) ((P.net θ).forward (k + 1 + (m + 1)) x)) = 0 := by
      rw [← Net.forward_add]
      exact hlast
    change ((P.net θ).shift (k + 1)).backward _ m (adjoint (fderiv ℝ
      (((P.net θ).shift (k + 1)).layer m)
      (((P.net θ).shift (k + 1)).forward m ((P.net θ).forward (k + 1) x))) _) = 0
    rw [h2]
    exact backward_zero _ _ m
  refine ⟨hδ, ?_, ?_⟩
  · have h := gradient_param P.toPNet θ x k (m + 1)
      (fun i _ => (P.differentiable_layer (k + 1 + i) (θ (k + 1 + i))).differentiableAt)
      (P.differentiable_param k _).differentiableAt (fun z => ‖z - y‖ ^ 2 / 2)
      (hasFDerivAt_half_sq y _).differentiableAt
    rw [h, hδ, map_zero]
  · have h := gradient_param P.toPNet θ x (k + 1 + m) 0
      (fun i hi => absurd hi (Nat.not_lt_zero i))
      (P.differentiable_param (k + 1 + m) _).differentiableAt
      (fun z => ‖z - y‖ ^ 2 / 2) (hasFDerivAt_half_sq y _).differentiableAt
    have h' : ∇ (fun t =>
        ‖(P.net (Function.update θ (k + 1 + m) t)).forward (k + 1 + (m + 1)) x - y‖ ^ 2 / 2)
        (θ (k + 1 + m)) = adjoint (fderiv ℝ (fun t => P.layer (k + 1 + m) t
          ((P.net θ).forward (k + 1 + m) x)) (θ (k + 1 + m)))
          ((P.net θ).forward (k + 1 + (m + 1)) x - y) := by
      rw [← gradient_half_sq y]
      exact h
    rw [h', strictParamUpdate, strictError_succ, hfwd (k + 1 + m) (by omega), hy']
    rfl

-- With any precisions, the fixed-prediction errors at a fixed point are the gradients of the
-- loss with respect to the forward activations, and the parameter updates are the negative
-- parameter gradients.
private theorem fpa_grad (x : EuclideanSpace ℝ (Fin (d 0))) (k m : ℕ)
    (ℒ : EuclideanSpace ℝ (Fin (d (k + 1 + m))) → ℝ)
    (prec : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (d ℓ)))
    (v : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ)))
    (hfix : ∀ ℓ, 1 ≤ ℓ → ℓ < k + 1 + m → fpaInference P θ x (k + 1 + m)
      (∇ ℒ ((P.net θ).forward (k + 1 + m) x)) prec v ℓ = 0)
    (hℒ : DifferentiableAt ℝ ℒ ((P.net θ).forward (k + 1 + m) x)) :
    fpaError P θ x (k + 1 + m) (∇ ℒ ((P.net θ).forward (k + 1 + m) x)) prec v (k + 1) =
      ∇ (ℒ ∘ ((P.net θ).shift (k + 1)).forward m) ((P.net θ).forward (k + 1) x) ∧
    fpaParamUpdate P θ x (k + 1 + m) (∇ ℒ ((P.net θ).forward (k + 1 + m) x)) prec v k =
      -∇ (fun t => ℒ ((P.net (Function.update θ k t)).forward (k + 1 + m) x)) (θ k) := by
  obtain ⟨h1, h2⟩ := fpa_core P θ x k m _ _ v hfix
  have hS : ((P.net θ).shift (k + 1)).DiffAlong ((P.net θ).forward (k + 1) x) m := fun i _ =>
    (P.differentiable_layer (k + 1 + i) (θ (k + 1 + i))).differentiableAt
  have hout : ((P.net θ).shift (k + 1)).forward m ((P.net θ).forward (k + 1) x) =
      (P.net θ).forward (k + 1 + m) x := (Net.forward_add (P.net θ) (k + 1) x m).symm
  refine ⟨?_, ?_⟩
  · rw [h1, gradient_comp_forward ((P.net θ).shift (k + 1)) (n := m) ℒ
      ((P.net θ).forward (k + 1) x) hS (by rw [hout]; exact hℒ), hout]
  · rw [h2, gradient_param P.toPNet θ x k m
      (fun i _ => (P.differentiable_layer (k + 1 + i) (θ (k + 1 + i))).differentiableAt)
      (P.differentiable_param k _).differentiableAt ℒ hℒ]

/-- **Fixed points under the fixed prediction assumption are backpropagation.** Let a feedforward
network have maps $f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer $\ell$ ($\ell \ge
1$) between Euclidean spaces, with parameters $\theta_\ell$ in Euclidean spaces, each map
differentiable in its input and in its parameters. Let the depth be $L = k + 1 + m$, let $x$ be an
input with forward pass $\hat v_0 = x$, $\hat v_\ell = f_\ell(\hat v_{\ell-1}; \theta_\ell)$, let
$\mathcal L$ be a loss on the output layer, differentiable at $\hat v_L$, and use the
fixed-prediction errors $\epsilon_\ell = \hat v_\ell - v_\ell$ for $\ell < L$ and $\epsilon_L =
\nabla \mathcal L(\hat v_L)$, held fixed. Suppose that the beliefs $v_\ell$ form a fixed point:
$dv_\ell = \epsilon_\ell - (\partial f_{\ell+1}(\hat v_\ell; \theta_{\ell+1})/\partial \hat
v_\ell)^* \epsilon_{\ell+1} = 0$ for $1 \le \ell \le L - 1$, with $^*$ the adjoint of the Fréchet
derivative. Then for the layer $\ell = k + 1$:
1. $\epsilon_\ell = \delta_\ell$, the backward pass of $\nabla \mathcal L(\hat v_L)$ through the
   maps $f_L, \dots, f_{\ell+1}$ at the forward pass;
2. $\epsilon_\ell = \partial \mathcal L/\partial \hat v_\ell$, the gradient at $\hat v_\ell$ of the
   loss of the forward pass from layer $\ell$ on;
3. the learning update $d\theta_{k+1} = -(\partial f_{k+1}(\hat v_k; \theta_{k+1})/\partial
   \theta_{k+1})^* \epsilon_{k+1}$ is $-\partial \mathcal L/\partial \theta_{k+1}$, the negative
   gradient of the loss of the forward pass as a function of $\theta_{k+1}$.

As $k$ and $m$ range over the decompositions of $L$, this covers every layer $\ell = 1, \dots, L$.

Source: Derived here from the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which credits [R. Rosenbaum, *On the relationship between predictive coding and backpropagation*
(Eqs (1)–(12) and the sections on strict predictive coding, the fixed prediction assumption, and
precision matrices in hidden layers)][rosenbaum2022relationship] (not read; unverified). -/
theorem fpa_fixedPoint_eq_backprop (x : EuclideanSpace ℝ (Fin (d 0))) (k m : ℕ)
    (ℒ : EuclideanSpace ℝ (Fin (d (k + 1 + m))) → ℝ) (v : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ)))
    (hfix : ∀ ℓ, 1 ≤ ℓ → ℓ < k + 1 + m → fpaInference P θ x (k + 1 + m)
      (∇ ℒ ((P.net θ).forward (k + 1 + m) x)) (fun _ => ContinuousLinearMap.id ℝ _) v ℓ = 0)
    (hℒ : DifferentiableAt ℝ ℒ ((P.net θ).forward (k + 1 + m) x)) :
    fpaError P θ x (k + 1 + m) (∇ ℒ ((P.net θ).forward (k + 1 + m) x))
        (fun _ => ContinuousLinearMap.id ℝ _) v (k + 1) =
      ((P.net θ).shift (k + 1)).backward ((P.net θ).forward (k + 1) x) m
        (∇ ℒ ((P.net θ).forward (k + 1 + m) x)) ∧
    fpaError P θ x (k + 1 + m) (∇ ℒ ((P.net θ).forward (k + 1 + m) x))
        (fun _ => ContinuousLinearMap.id ℝ _) v (k + 1) =
      ∇ (ℒ ∘ ((P.net θ).shift (k + 1)).forward m) ((P.net θ).forward (k + 1) x) ∧
    fpaParamUpdate P θ x (k + 1 + m) (∇ ℒ ((P.net θ).forward (k + 1 + m) x))
        (fun _ => ContinuousLinearMap.id ℝ _) v k =
      -∇ (fun t => ℒ ((P.net (Function.update θ k t)).forward (k + 1 + m) x)) (θ k) :=
  ⟨(fpa_core P θ x k m _ _ v hfix).1, fpa_grad P θ x k m ℒ _ v hfix hℒ⟩

/-- **Hidden-layer precisions do not change learning.** Let a feedforward network have maps
$f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer $\ell$ ($\ell \ge 1$) between
Euclidean spaces, with parameters $\theta_\ell$ in Euclidean spaces, each map differentiable in its
input and in its parameters. Let the depth be $L = k + 1 + m$, let $x$ be an input with forward pass
$\hat v_0 = x$, $\hat v_\ell = f_\ell(\hat v_{\ell-1}; \theta_\ell)$, let $\mathcal L$ be a loss on
the output layer, differentiable at $\hat v_L$, let $P_\ell$ be symmetric (self-adjoint) linear maps
on the layers, for instance precision matrices, and use the precision-weighted errors
$\tilde\epsilon_\ell = P_\ell(\hat v_\ell - v_\ell)$ for $\ell < L$ and $\tilde\epsilon_L = \nabla
\mathcal L(\hat v_L)$. Suppose that the beliefs $v_\ell$ form a fixed point of the inference
dynamics: $dv_\ell = \tilde\epsilon_\ell - (\partial f_{\ell+1}(\hat v_\ell;
\theta_{\ell+1})/\partial \hat v_\ell)^* \tilde\epsilon_{\ell+1} = 0$ for $1 \le \ell \le L - 1$,
with $^*$ the adjoint of the Fréchet derivative. Then, whatever the $P_\ell$:
1. $\tilde\epsilon_{k+1} = \partial \mathcal L/\partial \hat v_{k+1}$, the gradient at $\hat
   v_{k+1}$ of the loss of the forward pass from layer $k + 1$ on;
2. the learning update $d\theta_{k+1} = -(\partial f_{k+1}(\hat v_k; \theta_{k+1})/\partial
   \theta_{k+1})^* \tilde\epsilon_{k+1}$ is $-\partial \mathcal L/\partial \theta_{k+1}$.

The errors are the column-vector form of the page's $(\hat v_\ell - v_\ell) P_\ell$.

Source: Derived here from the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which states it when the fixed point exists and is unique, and credits [R. Rosenbaum, *On the
relationship between predictive coding and backpropagation* (Eqs (1)–(12) and the sections on strict
predictive coding, the fixed prediction assumption, and precision matrices in hidden
layers)][rosenbaum2022relationship] (not read; unverified). -/
theorem precision_fixedPoint_eq_backprop (x : EuclideanSpace ℝ (Fin (d 0))) (k m : ℕ)
    (ℒ : EuclideanSpace ℝ (Fin (d (k + 1 + m))) → ℝ)
    (prec : (ℓ : ℕ) →
      selfAdjoint (EuclideanSpace ℝ (Fin (d ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (d ℓ))))
    (v : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ)))
    (hfix : ∀ ℓ, 1 ≤ ℓ → ℓ < k + 1 + m → fpaInference P θ x (k + 1 + m)
      (∇ ℒ ((P.net θ).forward (k + 1 + m) x)) (fun ℓ => (prec ℓ : _ →L[ℝ] _)) v ℓ = 0)
    (hℒ : DifferentiableAt ℝ ℒ ((P.net θ).forward (k + 1 + m) x)) :
    fpaError P θ x (k + 1 + m) (∇ ℒ ((P.net θ).forward (k + 1 + m) x))
        (fun ℓ => (prec ℓ : _ →L[ℝ] _)) v (k + 1) =
      ∇ (ℒ ∘ ((P.net θ).shift (k + 1)).forward m) ((P.net θ).forward (k + 1) x) ∧
    fpaParamUpdate P θ x (k + 1 + m) (∇ ℒ ((P.net θ).forward (k + 1 + m) x))
        (fun ℓ => (prec ℓ : _ →L[ℝ] _)) v k =
      -∇ (fun t => ℒ ((P.net (Function.update θ k t)).forward (k + 1 + m) x)) (θ k) :=
  fpa_grad P θ x k m ℒ _ v hfix hℒ

/-- **An output precision re-weights the gradient.** Let a feedforward network have maps
$f_\ell(\,\cdot\,; \theta_\ell)$ from layer $\ell - 1$ to layer $\ell$ ($\ell \ge 1$) between
Euclidean spaces, with parameters $\theta_\ell$ in Euclidean spaces, each map differentiable in its
input and in its parameters. Let the depth be $L = k + 1 + m$, let $x$ be an input with forward pass
$\hat v_0 = x$, $\hat v_\ell = f_\ell(\hat v_{\ell-1}; \theta_\ell)$ and output $\hat y = \hat v_L$,
let $y$ be a label, let $P_\ell$ be symmetric (self-adjoint) linear maps on the hidden layers and
$P_L$ one on the output layer, for instance precision matrices, and use the errors
$\tilde\epsilon_\ell = P_\ell(\hat v_\ell - v_\ell)$ for $\ell < L$ and $\tilde\epsilon_L = P_L(\hat
y - y)$, the column-vector form of the page's $(\hat v_L - y) P_L$ for the squared loss. Suppose
that the beliefs $v_\ell$ form a fixed point, $dv_\ell = \tilde\epsilon_\ell - (\partial
f_{\ell+1}(\hat v_\ell; \theta_{\ell+1})/\partial \hat v_\ell)^* \tilde\epsilon_{\ell+1} = 0$ for $1
\le \ell \le L - 1$. Then the learning update is

$$d\theta_{k+1} = -\Big(\frac{\partial \hat y}{\partial \theta_{k+1}}\Big)^{*} P_L (\hat y - y),$$

the column-vector form of the page's $-\frac{\partial \mathcal L}{\partial \hat y} P_L
\frac{\partial \hat y}{\partial \theta_{k+1}}$, where $\partial \hat y/\partial \theta_{k+1}$ is the
Fréchet derivative of the output of the forward pass as a function of $\theta_{k+1}$ and $^*$ its
adjoint: only the output precision re-weights the gradient.

Source: Derived here from the repository page [Fixed points of predictive coding and the fixed
prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which credits [R. Rosenbaum, *On the relationship between predictive coding and backpropagation*
(Eqs (1)–(12) and the sections on strict predictive coding, the fixed prediction assumption, and
precision matrices in hidden layers)][rosenbaum2022relationship] (not read; unverified). -/
theorem outputPrecision_paramUpdate (x : EuclideanSpace ℝ (Fin (d 0))) (k m : ℕ)
    (y : EuclideanSpace ℝ (Fin (d (k + 1 + m))))
    (prec : (ℓ : ℕ) →
      selfAdjoint (EuclideanSpace ℝ (Fin (d ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (d ℓ))))
    (precOut : selfAdjoint
      (EuclideanSpace ℝ (Fin (d (k + 1 + m))) →L[ℝ] EuclideanSpace ℝ (Fin (d (k + 1 + m)))))
    (v : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ)))
    (hfix : ∀ ℓ, 1 ≤ ℓ → ℓ < k + 1 + m → fpaInference P θ x (k + 1 + m)
      ((precOut : _ →L[ℝ] _) ((P.net θ).forward (k + 1 + m) x - y))
      (fun ℓ => (prec ℓ : _ →L[ℝ] _)) v ℓ = 0) :
    fpaParamUpdate P θ x (k + 1 + m)
        ((precOut : _ →L[ℝ] _) ((P.net θ).forward (k + 1 + m) x - y))
        (fun ℓ => (prec ℓ : _ →L[ℝ] _)) v k =
      -adjoint (fderiv ℝ (fun t => (P.net (Function.update θ k t)).forward (k + 1 + m) x) (θ k))
        ((precOut : _ →L[ℝ] _) ((P.net θ).forward (k + 1 + m) x - y)) := by
  obtain ⟨-, h2⟩ := fpa_core P θ x k m _ _ v hfix
  have hS : ((P.net θ).shift (k + 1)).DiffAlong ((P.net θ).forward (k + 1) x) m := fun i _ =>
    (P.differentiable_layer (k + 1 + i) (θ (k + 1 + i))).differentiableAt
  have hΦ : (fun t => (P.net (Function.update θ k t)).forward (k + 1 + m) x) =
      ((P.net θ).shift (k + 1)).forward m ∘ fun t => P.layer k t ((P.net θ).forward k x) := by
    funext t
    rw [Net.forward_add, PNet.shift_update]
    change ((P.net θ).shift (k + 1)).forward m (P.layer k (Function.update θ k t k) _) = _
    rw [Function.update_self, PNet.forward_update_of_le P.toPNet θ k t x k le_rfl]
    rfl
  rw [h2, hΦ, fderiv_comp (θ k) (((P.net θ).shift (k + 1)).differentiableAt_forward _ m hS)
    (P.differentiable_param k _).differentiableAt, adjoint_comp, comp_apply,
    Net.backward_eq _ _ m hS]
  rfl

end Network

/-- **Strict predictive coding can agree with backpropagation away from critical points.** There is
a network on the real line whose maps $f_\ell(v; c) = c v$, for all $\ell$, are differentiable in
the input and in the parameter. For the network of depth $L = 2$ formed by its first two maps,
$f_1(v; a) = a v$ and $f_2(v; b) = b v$, take the parameters $a = 1$ and $b = 0$, the input $x = 1$,
the label $y = 1$, the squared loss $\mathcal L(\hat y) = \tfrac12 (\hat y - y)^2$ and the beliefs
$v_0 = v_1 = v_2 = 1$, so that $v_2 = y$. Then:
1. $v_1$ equals the forward pass $\hat v_1 = f_1(x; a)$;
2. the beliefs are a fixed point of strict predictive coding, $dv_1 = 0$;
3. the strict learning updates are $(da, db) = (0, 1)$;
4. the gradients of the loss of the forward pass are $\partial \mathcal L/\partial a = 0$ and
   $\partial \mathcal L/\partial b = -1$, so backpropagation also gives $(da, db) = (0, 1)$.

So the two rules agree at a point that is not critical for the loss. Real numbers appear as vectors
of $\mathbb R^1$, and the gradient in $b$ is that of the loss with $b$ varied and $a$ fixed.

Source: as stated on the repository page [Fixed points of predictive coding and the fixed prediction
assumption](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/part-01/predictive-coding-and-backpropagation/fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md),
which gives it against the source's claim that strict predictive coding agrees with backpropagation
only at critical points of the loss, and credits [R. Rosenbaum, *On the relationship between
predictive coding and backpropagation* (Eqs (1)–(12) and the sections on strict predictive coding,
the fixed prediction assumption, and precision matrices in hidden
layers)][rosenbaum2022relationship] (not read; unverified). -/
theorem strict_fixedPoint_counterexample :
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let φ : (k : ℕ) → EuclideanSpace ℝ (Fin 1) := fun k => if k = 0 then e else 0
    let v : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ => e
    let ℒ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z => ‖z - e‖ ^ 2 / 2
    ∃ Q : DifferentiablePNet (fun _ => 1) (fun _ => 1), (∀ k t w, Q.layer k t w = t 0 • w) ∧
      v 1 = (Q.net φ).forward 1 e ∧ strictInference Q φ v 1 = 0 ∧
      strictParamUpdate Q φ v 0 = 0 ∧ strictParamUpdate Q φ v 1 = e ∧
      ∇ (fun t => ℒ ((Q.net (Function.update φ 0 t)).forward 2 e)) (φ 0) = 0 ∧
      ∇ (fun t => ℒ ((Q.net (Function.update φ 1 t)).forward 2 e)) (φ 1) = -e := by
  intro e φ v ℒ
  have he : e 0 = 1 := by simp [e]
  have hne : ‖e‖ = 1 := by simp [e]
  have hee : ⟪e, e⟫_ℝ = 1 := by simp [e]
  have hφ0 : φ 0 = e := by simp [φ]
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hlin : ∀ w : EuclideanSpace ℝ (Fin 1), (fun t : EuclideanSpace ℝ (Fin 1) => t 0 • w) =
      ⇑((EuclideanSpace.proj (0 : Fin 1)).smulRight w) := fun w => by
    funext t
    simp
  let Q : DifferentiablePNet (fun _ => 1) (fun _ => 1) :=
    { layer := fun _ t w => t 0 • w
      differentiable_layer := fun _ t => by
        exact Differentiable.const_smul (𝕜 := ℝ) (f := fun w : EuclideanSpace ℝ (Fin 1) => w)
          differentiable_id (t 0)
      differentiable_param := fun _ w => by
        rw [hlin w]
        exact ContinuousLinearMap.differentiable _ }
  refine ⟨Q, fun _ _ _ => rfl, ?_⟩
  have hD : ∀ w t₀ : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fun t : EuclideanSpace ℝ (Fin 1) => t 0 • w) t₀ =
        (EuclideanSpace.proj (0 : Fin 1)).smulRight w := fun w t₀ => by
    rw [hlin]
    exact ContinuousLinearMap.fderiv _
  have hone : ∀ z : EuclideanSpace ℝ (Fin 1), z = ⟪e, z⟫_ℝ • e := fun z => by
    ext i
    fin_cases i
    simp [e, EuclideanSpace.inner_single_left]
  have hadj : ∀ w z : EuclideanSpace ℝ (Fin 1),
      adjoint ((EuclideanSpace.proj (0 : Fin 1)).smulRight w) z = ⟪w, z⟫_ℝ • e := fun w z => by
    rw [hone (adjoint _ z), adjoint_inner_right]
    simp [he]
  have hε1 : strictError Q φ v 1 = 0 := by
    rw [strictError_succ]
    change φ 0 0 • e - e = 0
    rw [hφ0, he, one_smul, sub_self]
  have hε2 : strictError Q φ v 2 = -e := by
    rw [strictError_succ]
    change φ 1 0 • e - e = -e
    rw [hφ1]
    simp
  have hzero : Q.layer 1 (φ 1) = fun _ => 0 := by
    funext w
    change φ 1 0 • w = 0
    rw [hφ1]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change e = φ 0 0 • e
    rw [hφ0, he, one_smul]
  · rw [strictInference, hε1, hε2, hzero, fderiv_const_apply, map_zero]
    exact sub_self _
  · rw [strictParamUpdate, hε1, map_zero, neg_zero]
  · rw [strictParamUpdate, hε2]
    change -adjoint (fderiv ℝ (fun t : EuclideanSpace ℝ (Fin 1) => t 0 • e) (φ 1)) (-e) = e
    rw [hD, hadj, inner_neg_right, hee, neg_smul, one_smul, neg_neg]
  · have hconst : (fun t => ℒ ((Q.net (Function.update φ 0 t)).forward 2 e)) = fun _ => ℒ 0 := by
      funext t
      congr 1
      change (Function.update φ 0 t 1) 0 • _ = 0
      rw [Function.update_of_ne (by decide), hφ1]
      simp
    rw [hconst]
    exact gradient_fun_const _ _
  · have hcomp : (fun t => ℒ ((Q.net (Function.update φ 1 t)).forward 2 e)) =
        (fun z => ‖z - e‖ ^ 2 / 2) ∘ fun t : EuclideanSpace ℝ (Fin 1) => t 0 • e := by
      funext t
      change ‖(Function.update φ 1 t 1) 0 • ((Function.update φ 1 t 0) 0 • e) - e‖ ^ 2 / 2 =
        ‖t 0 • e - e‖ ^ 2 / 2
      rw [Function.update_self, Function.update_of_ne (by decide), hφ0, he, one_smul]
    rw [hcomp, MetaMathlibExt.gradient_comp (hasFDerivAt_half_sq e _).differentiableAt
      (by rw [hlin]; exact ContinuousLinearMap.differentiableAt _), hD, gradient_half_sq, hadj,
      hφ1]
    simp [hne]



end Domains.Biology.Neuroscience.PredictiveCoding
