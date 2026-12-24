/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Approximate message passing and the Onsager reaction term

Approximate message passing (AMP) is a first-order iteration driven by a dense random matrix.
Each step applies the matrix to a coordinatewise function of the current iterate and subtracts
a memory term, the Onsager reaction term, whose coefficient is the empirical mean of the
derivative of that function at the current iterate.

* `symmetricAMP`: the symmetric iteration `x^{t+1} = W f_t(x^t) - b_t f_{t-1}(x^{t-1})` with
  `b_t = (1 / n) ∑_i f_t'(x^t_i)` and `f_{-1} ≡ 0` (Feng, Venkataramanan, Rush and Samworth,
  §2.1, recursion (5) in the numbering of arXiv:2105.02180v1, without auxiliary information).
* `compressedSensingAMP`: the Donoho–Maleki–Montanari iteration for compressed sensing,
  `r^t = y - A x^t + (1 / δ) r^{t-1} (1 / n) ∑_i η'_{t-1}(x^{t-1}_i + (Aᵀ r^{t-1})_i)` and
  `x^{t+1} = η_t(x^t + Aᵀ r^t)` from `x^0 = 0`, `r^{-1} = 0`.

Both iterations are defined pathwise, for any matrix: in the sources the symmetric iteration is
run with `W ∼ GOE(n)` (independent entries `W_ij ∼ N(0, 1/n)` for `i < j` and
`W_ii ∼ N(0, 2/n)`) and an initialization independent of `W`, and the compressed-sensing
iteration with a design matrix of i.i.d. `N(0, 1/m)` entries and `m / n → δ ∈ (0, ∞)`. The
derivative `f'` of a function `f : ℝ → ℝ` is `deriv f`, which is `0` wherever `f` is not
differentiable; for a Lipschitz `f` this is a bounded Borel function agreeing with the
derivative wherever it exists, as the sources require.

## References

* D. L. Donoho, A. Maleki and A. Montanari, "Message-passing algorithms for compressed
  sensing", *Proc. Natl. Acad. Sci. USA* 106 (2009), 18914–18919, Eqs. (1)–(2).
* M. Bayati and A. Montanari, "The dynamics of message passing on dense graphs, with
  applications to compressed sensing", *IEEE Trans. Inform. Theory* 57 (2011), 764–785, §1,
  Eq. (1.1), in the numbering of arXiv:1001.3448v4.
* O. Y. Feng, R. Venkataramanan, C. Rush and R. J. Samworth, "A unifying tutorial on
  approximate message passing", *Found. Trends Mach. Learn.* 15 (2022), 335–536, §2.1,
  recursion (5), in the numbering of arXiv:2105.02180v1.
-/

@[expose] public section

namespace MathlibExt.Probability.ApproximateMessagePassing

open Matrix

/-- **Symmetric AMP iteration with the Onsager reaction term** (Feng, Venkataramanan, Rush and
Samworth 2022, §2.1, recursion (5) in the numbering of arXiv:2105.02180v1). For a matrix
`W ∈ ℝ^{n×n}`, coordinatewise functions `f_t : ℝ → ℝ` (`t ≥ 0`) and an initialization
`x^0 ∈ ℝ^n`, the iterates `x^t ∈ ℝ^n` are `x^0`, `x^1 = W f_0(x^0)` and, for `t ≥ 0`,
`x^{t+2} = W f_{t+1}(x^{t+1}) - b_{t+1} f_t(x^t)` with the Onsager coefficient
`b_{t+1} = (1 / n) ∑_i f_{t+1}'(x^{t+1}_i)`: the recursion
`x^{t+1} = W f_t(x^t) - b_t f_{t-1}(x^{t-1})` with `f_{-1} ≡ 0`. Each `f_t` acts entrywise, and
`f_t'` is `deriv (f t)`, which is `0` where `f_t` is not differentiable. In the sources `W` is
symmetric with `W ∼ GOE(n)` and `x^0` is independent of `W`; the recursion is defined here for
every square matrix and all functions `f_t`, which the sources take Lipschitz. -/
noncomputable def symmetricAMP {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (f : ℕ → ℝ → ℝ)
    (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | 1 => W *ᵥ fun i => f 0 (x₀ i)
  | t + 2 =>
    W *ᵥ (fun i => f (t + 1) (symmetricAMP W f x₀ (t + 1) i)) -
      ((n : ℝ)⁻¹ * ∑ i, deriv (f (t + 1)) (symmetricAMP W f x₀ (t + 1) i)) •
        fun i => f t (symmetricAMP W f x₀ t i)

/-- **Donoho–Maleki–Montanari AMP iteration for compressed sensing** (Donoho, Maleki and
Montanari 2009, Eqs. (1)–(2); Bayati–Montanari 2011, §1, Eq. (1.1) in the numbering of
arXiv:1001.3448v4). For a design matrix
`A ∈ ℝ^{m×n}`, measurements `y ∈ ℝ^m`, coordinatewise denoisers `η_t : ℝ → ℝ` (`t ≥ 0`) and a
ratio `δ`, the value at `t` is the pair `(x^t, r^t) ∈ ℝ^n × ℝ^m` with `x^0 = 0`, `r^0 = y` and,
for `t ≥ 0`, `x^{t+1} = η_t(x^t + Aᵀ r^t)` and
`r^{t+1} = y - A x^{t+1} + (1 / δ) r^t (1 / n) ∑_i η_t'(x^t_i + (Aᵀ r^t)_i)`: the iteration
`r^t = y - A x^t + (1 / δ) r^{t-1} (1 / n) ∑_i η_{t-1}'(x^{t-1}_i + (Aᵀ r^{t-1})_i)` started from
`x^0 = 0` and `r^{-1} = 0`. Each `η_t` acts entrywise, `η_t'` is `deriv (η t)` (`0` where `η_t`
is not differentiable), and `1 / δ` is `0` when `δ = 0`. In the sources `A` has i.i.d.
`N(0, 1/m)` entries, `y = A x_0 + z`, and `δ` is the ratio `m / n` (Bayati–Montanari), or its
limit as `m, n → ∞`; the iteration is defined here for every matrix, measurement vector,
functions `η_t` and real `δ`. -/
noncomputable def compressedSensingAMP {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (η : ℕ → ℝ → ℝ) (δ : ℝ) : ℕ → (Fin n → ℝ) × (Fin m → ℝ)
  | 0 => (0, y)
  | t + 1 =>
    let u := (compressedSensingAMP A y η δ t).1 + Aᵀ *ᵥ (compressedSensingAMP A y η δ t).2
    let x : Fin n → ℝ := fun i => η t (u i)
    (x, y - A *ᵥ x +
      ((1 / δ) * ((n : ℝ)⁻¹ * ∑ i, deriv (η t) (u i))) • (compressedSensingAMP A y η δ t).2)

end MathlibExt.Probability.ApproximateMessagePassing
