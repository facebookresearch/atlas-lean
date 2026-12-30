/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.NeuralTangentKernel
public import Mathlib.Order.Filter.Curry
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Infinite-width limit of the neural tangent kernel

The target concerns the empirical kernel at initialization, with the hidden widths sent to
infinity in order from the input to the output.
-/

@[expose] public section

namespace WantedExt.ComputerScience.InfiniteWidthNTKLimitWanted

open Cslib.MachineLearning Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

/-- **Infinite-width limit of the neural tangent kernel.** Let $d,L \ge 1$, $\beta > 0$ and
let $\sigma : \mathbb{R} \to \mathbb{R}$ be Lipschitz. Take widths $n_0=d$,
$n_1,\ldots,n_L \ge 1$, $n_{L+1}=1$, with all weight and bias coordinates independent
standard Gaussians. Starting at $x \in \mathbb{R}^d$, layer $\ell$ sends $a$ to
$W^{(\ell)}a/\sqrt{n_\ell} + \beta b^{(\ell)}$, followed by coordinatewise $\sigma$ except
at the scalar output. The empirical kernel is the inner product of the two output gradients
with respect to all parameters at initialization.

Start both kernels at $\Sigma(x,y)=\Theta(x,y)=x^\top y/d + \beta^2$. In each of $L$ steps take
$(u,v)$ centred Gaussian with covariance the restriction of $\Sigma$ to $(x,y)$ and set
$\Sigma_{\mathrm{new}}(x,y)=\mathbb{E}[\sigma(u)\sigma(v)]+\beta^2$ and
$\Theta_{\mathrm{new}}(x,y)=\Theta(x,y)\mathbb{E}[\sigma'(u)\sigma'(v)]+\Sigma_{\mathrm{new}}(x,y)$.
Derivatives take the value zero where undefined.

The resulting $\Theta$ is positive semidefinite. For every fixed $x,y$ the empirical kernel
converges in probability to $\Theta(x,y)$ as $n_1,\ldots,n_L$ tend to infinity sequentially:
for every positive error tolerance the probability of at least that error tends to zero,
with $n_1$ the innermost limit and $n_L$ the outermost.

Source: A. Jacot, F. Gabriel, and C. Hongler, *Neural tangent kernel: convergence and
generalization in neural networks*, Advances in Neural Information Processing Systems 31
(NeurIPS 2018), Theorem 1.
<https://proceedings.neurips.cc/paper/2018/hash/5a4be1fa34e62bb8a6ec6b91d2462f5a-Abstract.html> -/
theorem_wanted infinite_width_ntk_limit (d L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (β : ℝ) (hβ : 0 < β) (σ : ℝ → ℝ) (K : ℝ≥0) (hσ : LipschitzWith K σ) :
    let Kernel := Matrix (Fin d → ℝ) (Fin d → ℝ) ℝ
    let moment (g : ℝ → ℝ) (S : Kernel) : Kernel := Matrix.of fun x y =>
      ∫ z, g (z 0) * g (z 1) ∂multivariateGaussian 0 (S.submatrix ![x, y] ![x, y])
    let base : Kernel := Matrix.of fun x y => dotProduct x y / d + β ^ 2
    let step (k : Kernel × Kernel) : Kernel × Kernel :=
      let S := Matrix.of fun x y => moment σ k.1 x y + β ^ 2
      (S, Matrix.of fun x y => k.2 x y * moment (deriv σ) k.1 x y + S x y)
    let Θ := (step^[L] (base, base)).2
    -- Appending a width makes it the outermost `eventually` in the iterated limit.
    let widths := Nat.rec (motive := fun m => Filter (Fin m → ℕ+)) (pure Fin.elim0)
      (fun _ f => map (Fin.snocEquiv fun _ => ℕ+) (atTop.curry f)) L
    Θ.PosSemidef ∧ ∀ (x y : Fin d → ℝ) (ε : ℝ), 0 < ε →
      let errorProb (w : Fin L → ℕ+) :=
        let n : Fin (L + 2) → ℕ := Fin.cons d (Fin.snoc (fun i => (w i : ℕ)) 1)
        -- Each row has one bias (`none`) and one weight per incoming coordinate (`some`).
        let Param := Σ ℓ : Fin (L + 1), Fin (n ℓ.succ) × Option (Fin (n ℓ.castSucc))
        let P := Fintype.card Param
        let F (θ : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin 2) :=
          let p (i : Param) := θ (Fintype.equivFin Param i)
          let output (u : Fin d → ℝ) :=
            let a := Fin.induction (motive := fun i : Fin (L + 2) => Fin (n i) → ℝ) u
              fun ℓ prev i =>
                let z := (∑ j, p ⟨ℓ, i, some j⟩ * prev j) / Real.sqrt (n ℓ.castSucc) +
                  β * p ⟨ℓ, i, none⟩
                if ℓ = Fin.last L then z else σ z
            a (Fin.last (L + 1)) ⟨0, by simp [n]⟩
          WithLp.toLp 2 ![output x, output y]
        stdGaussian (EuclideanSpace ℝ (Fin P))
          {θ | ε ≤ |NeuralTangentKernel.ntk P 2 F θ 0 1 - Θ x y|}
      Tendsto errorProb widths (𝓝 0)

end WantedExt.ComputerScience.InfiniteWidthNTKLimitWanted
