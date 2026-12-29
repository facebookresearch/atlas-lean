/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Robustness.IntervalBoundPropagation
import MathlibExt.Dynamics.IntervalPredictor

/-!
# Soundness of interval bound propagation

Consider a feedforward network of `L` affine layers whose hidden layers apply a nondecreasing
activation `φ` entrywise and whose last layer applies none. The endpoints that interval bound
propagation computes from an input box enclose, coordinatewise and at every input of the box, the
pre-activation of every layer `1, …, L` and the output of every hidden layer `1, …, L - 1`.

## Main results

* `Cslib.MachineLearning.IntervalBoundPropagation.interval_bound_propagation_sound`: the
  endpoints of `interval_bound_propagation` enclose the pre-activations of the layers and the
  outputs of the hidden layers.

## Implementation notes

The order on `EuclideanSpace ℝ (Fin n)` is coordinatewise (Mathlib's lattice structure, carried
over from functions `Fin n → ℝ`), so the hypotheses `l₀ ≤ u₀` and `x ∈ Set.Icc l₀ u₀` compare
coordinates.

The enclosure is proved layer by layer (`Fin.induction`). Once the output of the first `k` layers
lies between the endpoints `l_k` and `u_k`, `Matrix.mulVec_mem_Icc` puts the pre-activation of
layer `k + 1` between its endpoints, and a nondecreasing activation keeps the order. That lemma
writes the bounds with `A.map (max 0)` and `A.map (max 0) - A`, which are `positiveWeights A` and
`-negativeWeights A`. The induction also covers the input, where the endpoints are the input box,
and the output of the last layer, where they are its pre-activation endpoints.

## References

* [S. Gowal et al., *On the effectiveness of interval bound propagation for training verifiably
  robust models* (§3)][gowal2019effectivenessv4]
-/

public section

namespace Cslib.MachineLearning.IntervalBoundPropagation

open Cslib.MachineLearning.Backpropagation (Net)

-- Endpoints that follow the layerwise recursion of interval bound propagation, started from a
-- box that contains the input `x`, enclose the pre-activation of every layer and the output of
-- the first `ℓ` layers for every `ℓ ≤ L`.
private theorem enclosure_of_recursion {d : ℕ → ℕ} {L : ℕ} {N : Net d}
    {W : (k : Fin L) → Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ}
    {b : (k : Fin L) → EuclideanSpace ℝ (Fin (d (k + 1)))} {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hN : ∀ (k : Fin L) (x : EuclideanSpace ℝ (Fin (d k))) (i : Fin (d (k + 1))),
      N.layer k x i = if k.val + 1 < L then φ ((W k).mulVec x i + b k i)
        else (W k).mulVec x i + b k i)
    {s : Bounds d L} {l₀ u₀ x : EuclideanSpace ℝ (Fin (d 0))} (hl₀ : s.lower 0 = l₀)
    (hu₀ : s.upper 0 = u₀) (hx : x ∈ Set.Icc l₀ u₀)
    (hpreL : ∀ (k : Fin L) (i : Fin (d (k + 1))),
      s.preLower k i = (positiveWeights (W k)).mulVec (s.lower k.castSucc) i +
        (negativeWeights (W k)).mulVec (s.upper k.castSucc) i + b k i)
    (hpreU : ∀ (k : Fin L) (i : Fin (d (k + 1))),
      s.preUpper k i = (positiveWeights (W k)).mulVec (s.upper k.castSucc) i +
        (negativeWeights (W k)).mulVec (s.lower k.castSucc) i + b k i)
    (hlow : ∀ (k : Fin L) (i : Fin (d (k + 1))),
      s.lower k.succ i = if k.val + 1 < L then φ (s.preLower k i) else s.preLower k i)
    (hup : ∀ (k : Fin L) (i : Fin (d (k + 1))),
      s.upper k.succ i = if k.val + 1 < L then φ (s.preUpper k i) else s.preUpper k i) :
    (∀ (k : Fin L) (i : Fin (d (k + 1))),
      s.preLower k i ≤ (W k).mulVec (N.forward k x) i + b k i ∧
        (W k).mulVec (N.forward k x) i + b k i ≤ s.preUpper k i) ∧
    ∀ (ℓ : Fin (L + 1)) (i : Fin (d ℓ)),
      s.lower ℓ i ≤ N.forward ℓ x i ∧ N.forward ℓ x i ≤ s.upper ℓ i := by
  -- The matrices of `Matrix.mulVec_mem_Icc` in terms of `positiveWeights` and `negativeWeights`.
  have hW {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
      A.map (max 0) = positiveWeights A ∧ A.map (max 0) - A = -negativeWeights A := by
    constructor <;> ext a j <;>
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.neg_apply, positiveWeights,
        negativeWeights, Matrix.of_apply, max_comm (0 : ℝ)]
    linarith [min_add_max (A a j) 0]
  -- One affine step: bounds on the output of the first `k` layers bound the pre-activation of
  -- layer `k + 1`.
  have hpre (k : Fin L) (hk : ∀ i : Fin (d k.castSucc),
      s.lower k.castSucc i ≤ N.forward k.castSucc x i ∧
        N.forward k.castSucc x i ≤ s.upper k.castSucc i) (i : Fin (d (k + 1))) :
      s.preLower k i ≤ (W k).mulVec (N.forward k x) i + b k i ∧
        (W k).mulVec (N.forward k x) i + b k i ≤ s.preUpper k i := by
    have hbox := Matrix.mulVec_mem_Icc (W k) (x := N.forward k x) (fun j => (hk j).1)
      (fun j => (hk j).2)
    rw [(hW (W k)).2, (hW (W k)).1] at hbox
    simp only [Matrix.neg_mulVec, sub_neg_eq_add] at hbox
    rw [hpreL k i, hpreU k i]
    exact ⟨add_le_add_left (hbox.1 i) (b k i), add_le_add_left (hbox.2 i) (b k i)⟩
  have hout (ℓ : Fin (L + 1)) (i : Fin (d ℓ)) :
      s.lower ℓ i ≤ N.forward ℓ x i ∧ N.forward ℓ x i ≤ s.upper ℓ i := by
    induction ℓ using Fin.induction with
    | zero =>
      rw [hl₀, hu₀]
      exact ⟨hx.1 i, hx.2 i⟩
    | succ k ih =>
      have hz := hpre k ih i
      rw [hlow k i, hup k i]
      change _ ≤ N.layer k (N.forward k x) i ∧ N.layer k (N.forward k x) i ≤ _
      rw [hN k (N.forward k x) i]
      split_ifs
      · exact ⟨hφ hz.1, hφ hz.2⟩
      · exact hz
  exact ⟨fun k => hpre k (hout k.castSucc), hout⟩

/-- **Interval bound propagation encloses every layer.** Let $d_0, d_1, \dots$ be layer widths,
let $L \in \mathbb{N}$, and for $k < L$ let $W_k$ be a real $d_{k+1} \times d_k$ matrix and
$b_k \in \mathbb{R}^{d_{k+1}}$. Let $\phi : \mathbb{R} \to \mathbb{R}$ be nondecreasing. Let $N$ be
a feedforward network whose layer $f_k : \mathbb{R}^{d_k} \to \mathbb{R}^{d_{k+1}}$, for each
$k < L$, is $f_k(y) = \phi(W_k y + b_k)$, with $\phi$ applied entrywise, if $k + 1 < L$, and
$f_k(y) = W_k y + b_k$ if $k + 1 = L$. Write $N_n = f_{n-1} \circ \cdots \circ f_0$ for the map
computed by its first $n$ layers, with $N_0$ the identity. Let $l_0, u_0 \in \mathbb{R}^{d_0}$ with
$l_0 \le u_0$. Interval bound propagation computes from them endpoints
$l_k, u_k \in \mathbb{R}^{d_k}$ for $0 \le k \le L$ and
$\underline z_k, \overline z_k \in \mathbb{R}^{d_{k+1}}$ for $0 \le k < L$: it starts from the
given $l_0, u_0$ and, for each $k < L$, sets $\underline z_k = W_k^+ l_k + W_k^- u_k + b_k$ and
$\overline z_k = W_k^+ u_k + W_k^- l_k + b_k$, where $W^+_{ij} = \max(W_{ij}, 0)$ and
$W^-_{ij} = \min(W_{ij}, 0)$, and takes for $l_{k+1}, u_{k+1}$ the vectors
$\phi(\underline z_k), \phi(\overline z_k)$, with $\phi$ applied entrywise, if $k + 1 < L$, and
$\underline z_k, \overline z_k$ if $k + 1 = L$. Then for every $x \in \mathbb{R}^{d_0}$ with
$l_0 \le x \le u_0$, the pre-activations satisfy
$\underline z_k \le W_k N_k(x) + b_k \le \overline z_k$ for every $k < L$, and the outputs of the
hidden layers satisfy $l_\ell \le N_\ell(x) \le u_\ell$ for every $\ell$ with
$1 \le \ell \le L - 1$. All inequalities between vectors are coordinatewise.

Source: [S. Gowal et al., *On the effectiveness of interval bound propagation for training
verifiably robust models* (§3, eqs. (5)–(7) and Figure 2, pp. 3–4)][gowal2019effectivenessv4],
which states the enclosure for the input box of the points at $\ell_\infty$-distance at most
$\varepsilon$ from a given input, and for networks whose layers are affine maps or entrywise
increasing functions; the statement for every input box is derived here. -/
theorem interval_bound_propagation_sound {d : ℕ → ℕ} (L : ℕ) (N : Net d)
    (W : (k : Fin L) → Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (b : (k : Fin L) → EuclideanSpace ℝ (Fin (d (k + 1))))
    (φ : ℝ → ℝ) (hφ : Monotone φ)
    (hN : ∀ (k : Fin L) (x : EuclideanSpace ℝ (Fin (d k))) (i : Fin (d (k + 1))),
      N.layer k x i = if k.val + 1 < L then φ ((W k).mulVec x i + b k i)
        else (W k).mulVec x i + b k i)
    (l₀ u₀ : EuclideanSpace ℝ (Fin (d 0))) (h₀ : l₀ ≤ u₀)
    (x : EuclideanSpace ℝ (Fin (d 0))) (hx : x ∈ Set.Icc l₀ u₀) :
    let s := (interval_bound_propagation L N W b φ hφ hN l₀ u₀ h₀).1
    (∀ (k : Fin L) (i : Fin (d (k + 1))),
      s.preLower k i ≤ (W k).mulVec (N.forward k x) i + b k i ∧
        (W k).mulVec (N.forward k x) i + b k i ≤ s.preUpper k i) ∧
    ∀ ℓ : Fin (L + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) < L → ∀ i : Fin (d ℓ),
      s.lower ℓ i ≤ N.forward ℓ x i ∧ N.forward ℓ x i ≤ s.upper ℓ i := by
  obtain ⟨hl₀, hu₀, hs⟩ := (interval_bound_propagation L N W b φ hφ hN l₀ u₀ h₀).2
  obtain ⟨hpre, hout⟩ := enclosure_of_recursion hφ hN hl₀ hu₀ hx (fun k i => (hs k i).1)
    (fun k i => (hs k i).2.1) (fun k i => (hs k i).2.2.2.2.1) (fun k i => (hs k i).2.2.2.2.2)
  exact ⟨hpre, fun ℓ _ _ => hout ℓ⟩

end Cslib.MachineLearning.IntervalBoundPropagation
