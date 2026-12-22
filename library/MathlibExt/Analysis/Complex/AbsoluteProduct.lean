/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic

/-!
# Absolute convergence of a complex product

We use `SummationFilter.conditional ℕ` for both products. It takes limits along `Finset.range N`,
so evaluating the sequence at `n + 1` includes exactly the indices from `1` through `N`.
-/

@[expose] public section

namespace Complex

/-- For a complex sequence $a$ indexed from $1$ (ignoring $a_0$), the product of $1+a_n$
**converges absolutely to** $L \in \mathbb{C}$ if both of the following hold:

* Convergence to $L$: $\prod_{n=1}^N (1+a_n) \to L$ as $N \to \infty$, allowing $L=0$.
* Absolute convergence: $\prod_{n=1}^N (1+|a_n|)$ has a finite real limit as $N \to \infty$.
  This limit need not equal $L$.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§8.1,
Definition 8.1.1, pp. 195–196, and the paragraph before Proposition 8.1.4, p. 197)][lebl2026gcca]
(not read; unverified). -/
def HasAbsProdOneAdd (a : ℕ → ℂ) (L : ℂ) : Prop :=
  HasProd (fun n => 1 + a (n + 1)) L (.conditional ℕ) ∧
    Multipliable (fun n => 1 + ‖a (n + 1)‖) (.conditional ℕ)

end Complex
