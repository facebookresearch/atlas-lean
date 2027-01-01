/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.Instances.Real.Lemmas
public import WantedExt.Biology.CanalizingDepthWanted

/-!
# Expected number of attractors in random Boolean networks of canalizing depth one

A synchronous Boolean network on `n` nodes is a family `F : Fin n → Rule n` of update rules; it
moves a state `x : Fin n → ZMod 2` to `fun i => F i x`. An attractor of length `ℓ` is a cycle of
`ℓ` distinct states of this map. The rules of canalizing depth one are those of
`BooleanFunction.Canalizing.HasDepth f 1` from `WantedExt.Biology.CanalizingDepthWanted`: one
canalizing variable, then a noncanalizing core on the other variables. This file states, as a
target, that the expected number of attractors of length `ℓ` of a uniformly random network of
such rules converges as `n → ∞` to `1 / (ℓ P'(1))`, for the characteristic polynomial `P` of an
explicit `2^ℓ × 2^ℓ` matrix.

Cycles use Mathlib's `Function.periodicPts` and `Function.minimalPeriod`. The count of states of
exact period `m` in `WantedExt.Biology.Dynamics.ConjunctiveBooleanNetworkWanted` is not reused:
it is for states `Fin n → Bool`, while the rules of `CanalizingDepthWanted` act on
`Fin n → ZMod 2`.

## Main results

* `tendsto_expected_attractors_depth_one` (wanted): the limit of the expected number of
  attractors of length `ℓ`.

## References

* [E. Paul, G. Pogudin, W. Qin and R. Laubenbacher, *The dynamics of canalizing Boolean
  networks* (Section 7, Theorem 2, Eqs. (12)–(15))][paul2020canalizing]
-/

@[expose] public section

namespace BooleanFunction.Canalizing

open Filter Finset Function Polynomial
open scoped Topology

open Classical in
/-- **Expected number of attractors in random Boolean networks of canalizing depth one.** Fix
$\ell \ge 1$. For $\alpha, \beta \in \{0,1\}^\ell$ let $|\beta|$ be the number of ones of $\beta$,
$\bar\alpha$ the componentwise negation, and $s(\beta)_t = \beta_{t+1}$ (indices mod $\ell$) the
cyclic shift. Let $\phi(\alpha, \beta) = 2^{-|\beta|}$ if $\alpha \vee \beta = \beta$ and $0$
otherwise,
$$g(\alpha,\beta) = \tfrac14\bigl(\phi(\alpha,\beta) + \phi(\bar\alpha,\beta) +
  \phi(\alpha,\bar\beta) + \phi(\bar\alpha,\bar\beta)\bigr),$$
$G_\ell$ the real $2^\ell \times 2^\ell$ matrix $(G_\ell)_{a,b} = g(a, s(b))$ indexed by
$\{0,1\}^\ell$, and $P_{G_\ell}(t) = \det(tI - G_\ell)$ its characteristic polynomial.

A network on $n$ nodes is a family of $n$ update rules $f_i : \mathbb{F}_2^n \to \mathbb{F}_2$,
acting on states by $x \mapsto (f_1(x), \dots, f_n(x))$; an attractor of length $\ell$ is a cycle
of $\ell$ distinct states, counted here as the orbit $\{x, f(x), \dots, f^{\ell-1}(x)\}$ of a
periodic state $x$ of minimal period $\ell$. Let $A_{\ell,n}$ be the average number of
attractors of length $\ell$ over all networks on $n$ nodes whose rules all have canalizing
depth one (`HasDepth (F i) 1`), that is, the expected number for a network drawn uniformly from
them. Then
$$A_{\ell,n} \to \frac{1}{\ell\, P_{G_\ell}'(1)} \qquad (n \to \infty).$$

Source: [E. Paul, G. Pogudin, W. Qin and R. Laubenbacher, *The dynamics of canalizing Boolean
networks* (Section 7, Theorem 2, Eqs. (12)–(15))][paul2020canalizing]. -/
theorem_wanted tendsto_expected_attractors_depth_one (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    let φ : (Fin ℓ → Bool) → (Fin ℓ → Bool) → ℝ := fun α β =>
      if (fun t => α t || β t) = β then ((2 : ℝ) ^ (univ.filter fun t => β t = true).card)⁻¹
      else 0
    let g : (Fin ℓ → Bool) → (Fin ℓ → Bool) → ℝ := fun α β =>
      (φ α β + φ (fun t => !α t) β + φ α (fun t => !β t) +
        φ (fun t => !α t) (fun t => !β t)) / 4
    let G : Matrix (Fin ℓ → Bool) (Fin ℓ → Bool) ℝ :=
      Matrix.of fun a b => g a (b ∘ finRotate ℓ)
    let step : (n : ℕ) → (Fin n → Rule n) → (Fin n → ZMod 2) → Fin n → ZMod 2 :=
      fun _ F x i => F i x
    let attractors : (n : ℕ) → (Fin n → Rule n) → Finset (Finset (Fin n → ZMod 2)) :=
      fun n F => (univ.filter fun x => x ∈ periodicPts (step n F) ∧
          minimalPeriod (step n F) x = ℓ).image fun x =>
        (range ℓ).image fun t => (step n F)^[t] x
    let depthOne : (n : ℕ) → Finset (Fin n → Rule n) :=
      fun n => univ.filter fun F => ∀ i, HasDepth (F i) 1
    Tendsto (fun n => (∑ F ∈ depthOne n, ((attractors n F).card : ℝ)) / (depthOne n).card)
      atTop (𝓝 (1 / (ℓ * G.charpoly.derivative.eval 1)))

end BooleanFunction.Canalizing
