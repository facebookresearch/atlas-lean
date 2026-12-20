/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Backpropagation
public import Mathlib.Data.Matrix.Mul

/-!
# Interval bound propagation for feedforward neural networks

Interval bound propagation (IBP) sends a box of inputs, given by lower and upper endpoints, through
the layers of a feedforward network. At an affine layer with weight matrix `W` and bias `b`, the
pre-activation endpoints are `W⁺ l + W⁻ u + b` and `W⁺ u + W⁻ l + b`, where `W⁺` and `W⁻` keep the
positive and the negative entries of `W`; equivalently `W μ + b ∓ |W| r`, with the midpoint `μ` and
the half-width `r` of the incoming box. A nondecreasing activation is applied to both endpoints at
every hidden layer, and not after the last affine layer.

## Main definitions

* `Cslib.MachineLearning.IntervalBoundPropagation.Bounds`: the endpoints at every layer.
* `Cslib.MachineLearning.IntervalBoundPropagation.intervalBoundPropagation`: the endpoints that
  interval bound propagation computes from any weights, biases, function `φ` and input endpoints,
  with both forms of the pre-activation endpoints.
* `Cslib.MachineLearning.IntervalBoundPropagation.interval_bound_propagation`: the same endpoints
  for a feedforward network whose layers apply the weights, the biases and a nondecreasing
  activation `φ`.

## Implementation notes

The endpoints are computed layer by layer (`endpoints`). The two forms of the pre-activation
endpoints agree entrywise: `max w 0 * l + min w 0 * u = w * (u + l) / 2 - |w| * (u - l) / 2`, and
symmetrically, by cases on the sign of `w` (`max_mul_add_min_mul`).
-/

public section

namespace Cslib.MachineLearning.IntervalBoundPropagation

open Cslib.MachineLearning.Backpropagation (Net)

/-- **Layerwise interval bounds.** For layer widths $d : \mathbb{N} \to \mathbb{N}$ and a number
$L$ of affine layers, an element of `Bounds d L` consists of lower and upper endpoints
$l_k, u_k \in \mathbb{R}^{d_k}$ for $0 \le k \le L$, and lower and upper pre-activation endpoints
$\underline z_k, \overline z_k \in \mathbb{R}^{d_{k+1}}$ for $0 \le k < L$, all as vectors of
Euclidean spaces. No order between the endpoints is required.

Source: derived here. -/
structure Bounds (d : ℕ → ℕ) (L : ℕ) where
  /-- The lower endpoints $l_k$ after layer $k$, with $l_0$ the lower input endpoint. -/
  lower : (k : Fin (L + 1)) → EuclideanSpace ℝ (Fin (d k))
  /-- The upper endpoints $u_k$ after layer $k$, with $u_0$ the upper input endpoint. -/
  upper : (k : Fin (L + 1)) → EuclideanSpace ℝ (Fin (d k))
  /-- The lower pre-activation endpoints $\underline z_k$ of the affine map of layer $k + 1$. -/
  preLower : (k : Fin L) → EuclideanSpace ℝ (Fin (d (k + 1)))
  /-- The upper pre-activation endpoints $\overline z_k$ of the affine map of layer $k + 1$. -/
  preUpper : (k : Fin L) → EuclideanSpace ℝ (Fin (d (k + 1)))

/-- **Positive part of a matrix.** For a real $m \times n$ matrix $W$, `positiveWeights W` is the
$m \times n$ matrix $W^+$ with entries $W^+_{ij} = \max(W_{ij}, 0)$.

Source: derived here. -/
@[expose] noncomputable def positiveWeights {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => max (W i j) 0

/-- **Negative part of a matrix.** For a real $m \times n$ matrix $W$, `negativeWeights W` is the
$m \times n$ matrix $W^-$ with entries $W^-_{ij} = \min(W_{ij}, 0)$.

Source: derived here. -/
@[expose] noncomputable def negativeWeights {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => min (W i j) 0

/-- **Midpoint of a box.** For vectors $l, u$ of the Euclidean space $\mathbb{R}^n$,
`midpoint l u` is the function $\mu$ on $\{0, \dots, n - 1\}$ with $\mu_i = (u_i + l_i) / 2$.

Source: derived here. -/
@[expose] noncomputable def midpoint {n : ℕ} (l u : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun i => (u i + l i) / 2

/-- **Half-width of a box.** For vectors $l, u$ of the Euclidean space $\mathbb{R}^n$,
`halfWidth l u` is the function $r$ on $\{0, \dots, n - 1\}$ with $r_i = (u_i - l_i) / 2$.

Source: derived here. -/
@[expose] noncomputable def halfWidth {n : ℕ} (l u : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun i => (u i - l i) / 2

/-! ### The construction -/

/-- The lower and upper pre-activation endpoints of an affine layer with weights `W` and bias `b`
on the box with endpoints `l` and `u`. -/
private noncomputable def preEndpoints {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  (WithLp.toLp 2 fun i => (positiveWeights W).mulVec l i + (negativeWeights W).mulVec u i + b i,
    WithLp.toLp 2 fun i => (positiveWeights W).mulVec u i + (negativeWeights W).mulVec l i + b i)

/-- The lower and upper endpoints after the first `k` layers: the input endpoints for `k = 0`,
and for `k + 1` the pre-activation endpoints of layer `k + 1`, with `φ` applied when `k + 1 < L`.
-/
private noncomputable def endpoints {d : ℕ → ℕ} (L : ℕ)
    (W : (k : Fin L) → Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (b : (k : Fin L) → EuclideanSpace ℝ (Fin (d (k + 1)))) (φ : ℝ → ℝ)
    (l₀ u₀ : EuclideanSpace ℝ (Fin (d 0))) :
    (k : ℕ) → k ≤ L → EuclideanSpace ℝ (Fin (d k)) × EuclideanSpace ℝ (Fin (d k))
  | 0, _ => (l₀, u₀)
  | k + 1, h =>
    let p := endpoints L W b φ l₀ u₀ k (Nat.le_of_succ_le h)
    let z := preEndpoints (W ⟨k, h⟩) (b ⟨k, h⟩) p.1 p.2
    (WithLp.toLp 2 fun i => if k + 1 < L then φ (z.1 i) else z.1 i,
      WithLp.toLp 2 fun i => if k + 1 < L then φ (z.2 i) else z.2 i)

/-- The endpoints of `endpoints` at every layer, with the pre-activation endpoints between. -/
private noncomputable def bounds {d : ℕ → ℕ} (L : ℕ)
    (W : (k : Fin L) → Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (b : (k : Fin L) → EuclideanSpace ℝ (Fin (d (k + 1)))) (φ : ℝ → ℝ)
    (l₀ u₀ : EuclideanSpace ℝ (Fin (d 0))) : Bounds d L where
  lower k := (endpoints L W b φ l₀ u₀ k (Nat.lt_succ_iff.mp k.isLt)).1
  upper k := (endpoints L W b φ l₀ u₀ k (Nat.lt_succ_iff.mp k.isLt)).2
  preLower k := (preEndpoints (W k) (b k) (endpoints L W b φ l₀ u₀ k k.isLt.le).1
    (endpoints L W b φ l₀ u₀ k k.isLt.le).2).1
  preUpper k := (preEndpoints (W k) (b k) (endpoints L W b φ l₀ u₀ k k.isLt.le).1
    (endpoints L W b φ l₀ u₀ k k.isLt.le).2).2

/-- The two forms of an entry of the lower pre-activation endpoint agree: for real numbers $w$,
$l$ and $u$, $\max(w, 0) l + \min(w, 0) u = w (u + l) / 2 - |w| (u - l) / 2$. -/
private theorem max_mul_add_min_mul (w l u : ℝ) :
    max w 0 * l + min w 0 * u = w * ((u + l) / 2) - |w| * ((u - l) / 2) := by
  rcases le_total 0 w with h | h
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg h]
    ring
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos h]
    ring

-- The lower pre-activation endpoint in the midpoint form.
private theorem lower_eq_mid {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (positiveWeights W).mulVec l i + (negativeWeights W).mulVec u i =
      W.mulVec (midpoint l u) i - (Matrix.of fun a j => |W a j|).mulVec (halfWidth l u) i := by
  simp only [Matrix.mulVec, dotProduct, positiveWeights, negativeWeights, midpoint, halfWidth,
    Matrix.of_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => max_mul_add_min_mul _ _ _

-- The upper pre-activation endpoint in the midpoint form.
private theorem upper_eq_mid {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (positiveWeights W).mulVec u i + (negativeWeights W).mulVec l i =
      W.mulVec (midpoint l u) i + (Matrix.of fun a j => |W a j|).mulVec (halfWidth l u) i := by
  simp only [Matrix.mulVec, dotProduct, positiveWeights, negativeWeights, midpoint, halfWidth,
    Matrix.of_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [max_mul_add_min_mul]
  ring

/-- **Interval bound propagation with an arbitrary activation.** Let $d : \mathbb{N} \to \mathbb{N}$
give the layer widths and let $L$ be a number of affine layers. Let $W_k$ be real
$d_{k+1} \times d_k$ matrices and $b_k \in \mathbb{R}^{d_{k+1}}$ for $k < L$, let
$\phi : \mathbb{R} \to \mathbb{R}$ be any function, and let $l_0, u_0 \in \mathbb{R}^{d_0}$.
Write $W^+$ and $W^-$ for the entrywise maximum and minimum of a matrix $W$ with $0$, $|W|$ for its
entrywise absolute value, and $\mu = (u + l)/2$ and $r = (u - l)/2$ for the midpoint and the
half-width of $l, u$. This gives interval bounds $s$ (`Bounds d L`) with lower and upper endpoints
$l_0, u_0$ at layer $0$ such that, for every $k < L$, the pre-activation endpoints of layer $k + 1$
are $\underline z_k = W_k^+ l_k + W_k^- u_k + b_k = W_k \mu_k + b_k - |W_k| r_k$ and
$\overline z_k = W_k^+ u_k + W_k^- l_k + b_k = W_k \mu_k + b_k + |W_k| r_k$, where $l_k, u_k$ are
the endpoints at layer $k$ and $\mu_k, r_k$ their midpoint and half-width, and the endpoints at
layer $k + 1$ are $\phi(\underline z_k), \phi(\overline z_k)$, entrywise, when $k + 1 < L$
and $\underline z_k, \overline z_k$ when $k + 1 = L$. If $L = 0$, the bounds consist of the input
endpoints only.

Source: derived here. -/
noncomputable def intervalBoundPropagation {d : ℕ → ℕ} (L : ℕ)
    (W : (k : Fin L) → Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (b : (k : Fin L) → EuclideanSpace ℝ (Fin (d (k + 1))))
    (φ : ℝ → ℝ) (l₀ u₀ : EuclideanSpace ℝ (Fin (d 0))) :
    {s : Bounds d L //
      s.lower 0 = l₀ ∧ s.upper 0 = u₀ ∧
      ∀ (k : Fin L) (i : Fin (d (k + 1))),
        s.preLower k i = (positiveWeights (W k)).mulVec (s.lower k.castSucc) i +
          (negativeWeights (W k)).mulVec (s.upper k.castSucc) i + b k i ∧
        s.preUpper k i = (positiveWeights (W k)).mulVec (s.upper k.castSucc) i +
          (negativeWeights (W k)).mulVec (s.lower k.castSucc) i + b k i ∧
        s.preLower k i = (W k).mulVec (midpoint (s.lower k.castSucc)
          (s.upper k.castSucc)) i + b k i -
          (Matrix.of fun a j => |W k a j|).mulVec
            (halfWidth (s.lower k.castSucc) (s.upper k.castSucc)) i ∧
        s.preUpper k i = (W k).mulVec (midpoint (s.lower k.castSucc)
          (s.upper k.castSucc)) i + b k i +
          (Matrix.of fun a j => |W k a j|).mulVec
            (halfWidth (s.lower k.castSucc) (s.upper k.castSucc)) i ∧
        s.lower k.succ i = (if k.val + 1 < L then φ (s.preLower k i)
          else s.preLower k i) ∧
        s.upper k.succ i = (if k.val + 1 < L then φ (s.preUpper k i)
          else s.preUpper k i)} := by
  refine ⟨bounds L W b φ l₀ u₀, rfl, rfl, fun k i => ?_⟩
  have h₁ : (bounds L W b φ l₀ u₀).preLower k i = (positiveWeights (W k)).mulVec
      ((bounds L W b φ l₀ u₀).lower k.castSucc) i + (negativeWeights (W k)).mulVec
      ((bounds L W b φ l₀ u₀).upper k.castSucc) i + b k i := rfl
  have h₂ : (bounds L W b φ l₀ u₀).preUpper k i = (positiveWeights (W k)).mulVec
      ((bounds L W b φ l₀ u₀).upper k.castSucc) i + (negativeWeights (W k)).mulVec
      ((bounds L W b φ l₀ u₀).lower k.castSucc) i + b k i := rfl
  refine ⟨h₁, h₂, ?_, ?_, rfl, rfl⟩
  · rw [h₁, lower_eq_mid]
    ring
  · rw [h₂, upper_eq_mid]
    ring

-- The construction is `intervalBoundPropagation`, which uses neither the network `N` with its
-- description `hN`, nor the monotonicity `hφ` of `φ`, nor `h₀ : l₀ ≤ u₀`. The name, with its
-- underscores, is the name of the page's declaration.
set_option linter.unusedVariables false in
/-- **Interval bound propagation (IBP).** Consider a feedforward network of $L$ affine layers
with a nondecreasing coordinatewise activation $\phi$ after each hidden layer. Start with lower
and upper endpoints $l_0\le u_0$. At a layer with weight matrix $W$, bias $b$ and incoming
endpoints $l,u$, let $W^+_{ij}=\max(W_{ij},0)$ and $W^-_{ij}=\min(W_{ij},0)$. Set
$\mu=(u+l)/2$ and $r=(u-l)/2$. The preactivation endpoints are
$\underline z=W^+l+W^-u+b=W\mu+b-|W|r$ and $\overline z=W^+u+W^-l+b=W\mu+b+|W|r$,
where $|W|$ is entrywise. Use $\phi(\underline z),\phi(\overline z)$ as the next endpoints at a
hidden layer and $\underline z,\overline z$ at the final affine layer. If $L=0$, keep the input
endpoints.

Sources: Gowal et al., *Scalable verified training for provably robust image classification*,
ICCV 2019, Section 3, https://doi.org/10.1109/ICCV.2019.00494; Mirman, Gehr and Vechev,
*Differentiable abstract interpretation for provably robust neural networks*, ICML 2018,
Section 3, https://proceedings.mlr.press/v80/mirman18b.html. -/
@[expose, nolint unusedArguments defsWithUnderscore]
noncomputable def interval_bound_propagation {d : ℕ → ℕ} (L : ℕ) (N : Net d)
    (W : (k : Fin L) → Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (b : (k : Fin L) → EuclideanSpace ℝ (Fin (d (k + 1))))
    (φ : ℝ → ℝ) (hφ : Monotone φ)
    (hN : ∀ (k : Fin L) (x : EuclideanSpace ℝ (Fin (d k))) (i : Fin (d (k + 1))),
      N.layer k x i = if k.val + 1 < L then φ ((W k).mulVec x i + b k i)
        else (W k).mulVec x i + b k i)
    (l₀ u₀ : EuclideanSpace ℝ (Fin (d 0))) (h₀ : l₀ ≤ u₀) :
    {s : Bounds d L //
      s.lower 0 = l₀ ∧ s.upper 0 = u₀ ∧
      ∀ (k : Fin L) (i : Fin (d (k + 1))),
        s.preLower k i = (positiveWeights (W k)).mulVec (s.lower k.castSucc) i +
          (negativeWeights (W k)).mulVec (s.upper k.castSucc) i + b k i ∧
        s.preUpper k i = (positiveWeights (W k)).mulVec (s.upper k.castSucc) i +
          (negativeWeights (W k)).mulVec (s.lower k.castSucc) i + b k i ∧
        s.preLower k i = (W k).mulVec (midpoint (s.lower k.castSucc)
          (s.upper k.castSucc)) i + b k i -
          (Matrix.of fun a j => |W k a j|).mulVec
            (halfWidth (s.lower k.castSucc) (s.upper k.castSucc)) i ∧
        s.preUpper k i = (W k).mulVec (midpoint (s.lower k.castSucc)
          (s.upper k.castSucc)) i + b k i +
          (Matrix.of fun a j => |W k a j|).mulVec
            (halfWidth (s.lower k.castSucc) (s.upper k.castSucc)) i ∧
        s.lower k.succ i = (if k.val + 1 < L then φ (s.preLower k i)
          else s.preLower k i) ∧
        s.upper k.succ i = (if k.val + 1 < L then φ (s.preUpper k i)
          else s.preUpper k i)} :=
  intervalBoundPropagation L W b φ l₀ u₀

end Cslib.MachineLearning.IntervalBoundPropagation
