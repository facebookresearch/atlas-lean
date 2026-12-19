/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.PoissonWeakConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

open Filter
open scoped Topology

namespace MathlibExt.Combinatorics.PoissonGeneratingFunctionWanted

def exponentialSeriesDomain (a : ℕ → ℂ) : Set ℂ :=
  {z | ∃ s : ℂ, Tendsto
    (fun n : ℕ => ∑ k ∈ Finset.range n, a k * z ^ k / (k.factorial : ℂ))
    atTop (𝓝 s)}

/-- **Poisson generating function of a sequence.**
For a complex sequence $(a_k)_{k\ge0}$, the domain consists of the points $z\in\mathbb C$ where
$\sum_{k\ge0}a_k z^k/k!$ converges in increasing index order. If $s$ is its sum,
the Poisson generating function takes the value $e^{-z}s$ at $z$.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*,
1st ed., Cambridge University Press, 2009, §VIII.5.3, p. 572, before Eq. (60),
<https://ac.cs.princeton.edu/home/AC.pdf>. -/
def_wanted poissonGeneratingFunction (a : ℕ → ℂ) :
    {α : exponentialSeriesDomain a → ℂ //
      ∀ (z : exponentialSeriesDomain a) (s : ℂ),
        Tendsto
          (fun n : ℕ => ∑ k ∈ Finset.range n,
            a k * (z : ℂ) ^ k / (k.factorial : ℂ))
          atTop (𝓝 s) →
        α z = Complex.exp (-(z : ℂ)) * s}

end MathlibExt.Combinatorics.PoissonGeneratingFunctionWanted
