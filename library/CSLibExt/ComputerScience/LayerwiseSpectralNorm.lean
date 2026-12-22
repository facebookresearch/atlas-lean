/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Backpropagation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Layerwise spectral-norm bound for feedforward networks

## Main results

* `Cslib.MachineLearning.Backpropagation.Net.norm_forward_sub_le_prod_spectral_norm`
  bounds the Euclidean Lipschitz constant by the product of the spectral norms of the
  weights, for any depth `L : ℕ` and widths `d k : ℕ`, arbitrary biases, coordinatewise 1-Lipschitz
  hidden activations, and an affine output layer. The proof bounds each layer using
  coordinatewise norm comparison and the matrix operator norm, then inducts on depth.

## References

* M. Fazlyab, A. Robey, H. Hassani, M. Morari and G. J. Pappas,
  *Efficient and accurate estimation of Lipschitz constants for deep neural networks*,
  NeurIPS 2019, Section 2,
  https://proceedings.neurips.cc/paper_files/paper/2019/hash/95e1533eb1b20a97777749fb94fdb944-Abstract.html.
* A. Virmaux and K. Scaman, *Lipschitz regularity of deep neural networks: analysis and
  efficient estimation*, NeurIPS 2018, Proposition 1 (Section 4),
  https://proceedings.neurips.cc/paper/2018/hash/d54e99a6c03704e95e6965532dec148b-Abstract.html.
-/

public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Backpropagation

open scoped Matrix Matrix.Norms.L2Operator BigOperators

/-- **Layerwise spectral-norm product bound on the Lipschitz constant.** Let `L : ℕ`, let the
widths `d 0, …, d L : ℕ` be arbitrary natural numbers (possibly zero), and let `N : Net d` have
real weight matrices `W k` and arbitrary biases `b k`. At depth `L = 0`, `N.forward 0` is the
identity and the empty product is `1`. For `L ≥ 1`, layer `k` with `k + 1 < L` applies the scalar
1-Lipschitz activation `φ` coordinatewise to `W k *ᵥ x + b k`, and the output layer `k + 1 = L` is
affine with no activation. Then, for all inputs `x, y`,
`‖N.forward L x - N.forward L y‖ ≤ (∏ k ∈ Finset.range L, ‖W k‖) * ‖x - y‖`.
All vector norms are Euclidean and all matrix norms are the induced spectral operator norms over
the closed unit ball `‖v‖₂ ≤ 1` (well defined even at zero width).
Here `W k` is the mathematical matrix $W_{k+1}$, so depth one is a single affine map.
The sources assume positive depth `L ≥ 1` and positive widths; the cases `L = 0` and zero widths
are derived here.

Sources: M. Fazlyab, A. Robey, H. Hassani, M. Morari and G. J. Pappas,
*Efficient and accurate estimation of Lipschitz constants for deep neural networks*,
NeurIPS 2019, Section 2,
https://proceedings.neurips.cc/paper_files/paper/2019/hash/95e1533eb1b20a97777749fb94fdb944-Abstract.html;
A. Virmaux and K. Scaman, *Lipschitz regularity of deep neural networks: analysis and
efficient estimation*, NeurIPS 2018, Proposition 1 (Section 4),
https://proceedings.neurips.cc/paper/2018/hash/d54e99a6c03704e95e6965532dec148b-Abstract.html. -/
public theorem Net.norm_forward_sub_le_prod_spectral_norm
    {d : ℕ → ℕ} (N : Net d) (L : ℕ)
    (W : (k : ℕ) → Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (b : (k : ℕ) → EuclideanSpace ℝ (Fin (d (k + 1))))
    (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ)
    (hhidden : ∀ k : ℕ, k + 1 < L →
      ∀ (x : EuclideanSpace ℝ (Fin (d k))) (i : Fin (d (k + 1))),
        N.layer k x i = φ ((W k *ᵥ x) i + b k i))
    (houtput : ∀ k : ℕ, k + 1 = L →
      ∀ (x : EuclideanSpace ℝ (Fin (d k))) (i : Fin (d (k + 1))),
        N.layer k x i = (W k *ᵥ x) i + b k i) :
    ∀ x y : EuclideanSpace ℝ (Fin (d 0)),
      ‖N.forward L x - N.forward L y‖ ≤
        (∏ k ∈ Finset.range L, ‖W k‖) * ‖x - y‖ := by
  have hlayer (k : ℕ) (hk : k + 1 ≤ L)
      (u v : EuclideanSpace ℝ (Fin (d k))) :
      ‖N.layer k u - N.layer k v‖ ≤ ‖W k‖ * ‖u - v‖ := by
    let z := (EuclideanSpace.equiv (Fin (d (k + 1))) ℝ).symm (W k *ᵥ (u - v))
    calc
      ‖N.layer k u - N.layer k v‖ ≤ ‖z‖ := by
        apply norm_le_norm_of_abs_le_abs
        intro i
        change |N.layer k u i - N.layer k v i| ≤ |(W k *ᵥ (u - v)) i|
        rw [Matrix.mulVec_sub, Pi.sub_apply]
        by_cases hh : k + 1 < L
        · rw [hhidden k hh u i, hhidden k hh v i]
          simpa only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub]
            using hφ.dist_le_mul ((W k *ᵥ u) i + b k i) ((W k *ᵥ v) i + b k i)
        · have ho : k + 1 = L := Nat.le_antisymm hk (Nat.le_of_not_gt hh)
          rw [houtput k ho u i, houtput k ho v i]
          rw [add_sub_add_right_eq_sub]
      _ ≤ ‖W k‖ * ‖u - v‖ := Matrix.l2_opNorm_mulVec (W k) (u - v)
  have hforward : ∀ n ≤ L, ∀ x y : EuclideanSpace ℝ (Fin (d 0)),
      ‖N.forward n x - N.forward n y‖ ≤
        (∏ k ∈ Finset.range n, ‖W k‖) * ‖x - y‖ := by
    intro n
    induction n with
    | zero =>
      intro _ x y
      simp only [Net.forward, Finset.range_zero, Finset.prod_empty, one_mul, le_refl]
    | succ n ih =>
      intro hn x y
      calc
        ‖N.forward (n + 1) x - N.forward (n + 1) y‖ ≤
            ‖W n‖ * ‖N.forward n x - N.forward n y‖ :=
          hlayer n hn (N.forward n x) (N.forward n y)
        _ ≤ ‖W n‖ * ((∏ k ∈ Finset.range n, ‖W k‖) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn) x y) (norm_nonneg _)
        _ = (∏ k ∈ Finset.range (n + 1), ‖W k‖) * ‖x - y‖ := by
          simp only [Finset.prod_range_succ, mul_assoc, mul_left_comm]
  exact hforward L le_rfl

end Cslib.MachineLearning.Backpropagation
