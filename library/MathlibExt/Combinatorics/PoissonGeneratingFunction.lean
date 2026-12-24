/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PoissonWeakConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Poisson generating function of a sequence

For a complex sequence $(a_k)_{k \ge 0}$, the Poisson generating function multiplies the sum of the
exponential series $\sum_{k \ge 0} a_k z^k / k!$ by $e^{-z}$. It is defined at the points $z$ where
that series converges in increasing index order. At a real point $\lambda \ge 0$ its value is the
Poisson-weighted sum $\sum_{k \ge 0} a_k e^{-\lambda} \lambda^k / k!$, taken in increasing index
order. When this series converges absolutely, it is the expected value of $a_N$ for a Poisson random
variable $N$ with mean $\lambda$.

## Main definitions

* `exponentialSeriesDomain a`: the points where the exponential series of `a` converges in
  increasing index order. It has no docstring, so it gets no page of its own.
* `poissonGeneratingFunction a`: the Poisson generating function, on that domain.

## Implementation notes

At each point of the domain the value is $e^{-z}$ times a limit of the partial sums, chosen with
`Classical.choose`; limits in `ℂ` are unique, so it is $e^{-z} s$ for every sum $s$ of the series.
The statement has no hypotheses.

## References

* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§VIII.5.3, p. 572)][flajolet2009analytic]
-/

@[expose] public section

open Filter
open scoped Topology

namespace MathlibExt.Combinatorics.PoissonGeneratingFunctionWanted

-- The points where the exponential series of `a` converges in increasing index order.
@[nolint docBlame]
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
noncomputable def poissonGeneratingFunction (a : ℕ → ℂ) :
    {α : exponentialSeriesDomain a → ℂ //
      ∀ (z : exponentialSeriesDomain a) (s : ℂ),
        Tendsto
          (fun n : ℕ => ∑ k ∈ Finset.range n,
            a k * (z : ℂ) ^ k / (k.factorial : ℂ))
          atTop (𝓝 s) →
        α z = Complex.exp (-(z : ℂ)) * s} :=
  ⟨fun z => Complex.exp (-(z : ℂ)) * Classical.choose (p := fun s : ℂ => Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range n, a k * (z : ℂ) ^ k / (k.factorial : ℂ)) atTop (𝓝 s)) z.2,
    fun z _ hs => congrArg (Complex.exp (-(z : ℂ)) * ·)
      (tendsto_nhds_unique (Classical.choose_spec z.2) hs)⟩

end MathlibExt.Combinatorics.PoissonGeneratingFunctionWanted
