/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OneHiddenLayerNet
public import Mathlib.Data.PNat.Defs

/-!
# Shallow ridge networks of fixed width

We collect the scalar outputs of `oneHiddenLayerNet` as its weights and biases vary.
-/

@[expose] public section

namespace Cslib.MachineLearning.OneHiddenLayerNet

/-- For positive integers $M,q$ and any activation $\sigma : \mathbb R \to \mathbb R$,
Poggio et al. define $S_{M,q}(\sigma)$ to consist of the functions
$g : \mathbb R^q \to \mathbb R$ for which some real parameters $w_{j,i}, b_j, a_j$ give

$$
g(x) = \sum_{j=1}^M a_j\,\sigma\!\left(\sum_{i=1}^q w_{j,i} x_i + b_j\right)
$$

for every $x \in \mathbb R^q$. The $M$ hidden units include those with $a_j = 0$.

Source: [T. Poggio, H. Mhaskar, L. Rosasco, B. Miranda, and Q. Liao, *Why and when can deep-but
not shallow-networks avoid the curse of dimensionality: a review* (Section 3.2, definition of the
shallow network class)][poggio2017why] (not read; unverified). -/
def shallowRidgeNetworkClass (M q : ℕ+) (σ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin q) → ℝ) :=
  {g | ∃ (w : Fin M → EuclideanSpace ℝ (Fin q)) (b a : Fin M → ℝ),
    ∀ x, g x = (oneHiddenLayerNet q M σ w b a).forward 2 x 0}

end Cslib.MachineLearning.OneHiddenLayerNet
