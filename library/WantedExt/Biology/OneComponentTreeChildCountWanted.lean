/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TreeChildNetworkGrowth

/-!
# Asymptotic count of one-component tree-child networks

A tree-child network is *one-component* if the child of every reticulation node is a leaf. Fuchs,
Yu and Zhang give the exact count `1-TC(n,k)` of one-component tree-child networks with `n`
labelled leaves and `k` reticulations (after Cardona and Zhang), the first-order asymptotics of
their total `1-TC(n)`, and those of the number `1-TĈ(N)` of one-component tree-child networks
whose `N` non-root nodes are all labelled. Networks, presentations and their isomorphism are those
of `Domains.Biology.Phylogenetics.TreeChildNetworkGrowth` (root of out-degree one, no parallel
edges).

## Main definitions

* `IsOneComponent`, `oneComponentCount`, `oneComponentTotal`, `oneComponentNodeLabelledCount`.

## Main statements

* `oneComponentTreeChild_count`.

## References

* M. Fuchs, G.-R. Yu and L. Zhang, "On the asymptotic growth of the number of tree-child
  networks", *European Journal of Combinatorics* 93 (2021), 103278,
  https://doi.org/10.1016/j.ejc.2020.103278; arXiv:2003.08049, Theorem 1 and Section 6.
-/

@[expose] public section

namespace WantedExt.Biology.OneComponentTreeChildCountWanted

open Filter Topology Asymptotics
open WantedExt.Biology.TreeChildNetworkGrowthWanted

noncomputable section

/-- A network on the root `none` and the non-root vertices `Fin N` is *one-component* if every
reticulation node (in-degree 2) is directly followed by a leaf: each of its children has
out-degree 0.

Source: M. Fuchs, G.-R. Yu and L. Zhang, "On the asymptotic growth of the number of tree-child
networks", *European Journal of Combinatorics* 93 (2021), 103278,
https://doi.org/10.1016/j.ejc.2020.103278; arXiv:2003.08049, Definition 3. -/
def IsOneComponent (N : ℕ) (G : Digraph (Option (Fin N))) : Prop :=
  ∀ v w, inDegree G v = 2 → G.Adj v w → outDegree G w = 0

/-- Presentations (`LeafLabelledPresentation`) of one-component tree-child networks with `n`
labelled leaves and `k` reticulations.

Source: M. Fuchs, G.-R. Yu and L. Zhang, "On the asymptotic growth of the number of tree-child
networks", *European Journal of Combinatorics* 93 (2021), 103278,
https://doi.org/10.1016/j.ejc.2020.103278; arXiv:2003.08049, Definitions 1 and 3. -/
def OneComponentPresentation (n k : ℕ) :=
  {p : LeafLabelledPresentation n k // IsOneComponent (2 * (n + k) - 1) p.val.1}

/-- `1-TC(n,k)`: the number of one-component tree-child networks with `n` labelled leaves and `k`
reticulations, up to root- and label-preserving isomorphism (`LeafLabelledIso`).

Source: M. Fuchs, G.-R. Yu and L. Zhang, "On the asymptotic growth of the number of tree-child
networks", *European Journal of Combinatorics* 93 (2021), 103278,
https://doi.org/10.1016/j.ejc.2020.103278; arXiv:2003.08049, Section 6. -/
def oneComponentCount (n k : ℕ) : ℕ :=
  Nat.card (Quot fun p q : OneComponentPresentation n k ↦ LeafLabelledIso n k p.val q.val)

/-- `1-TC(n) = ∑ₖ 1-TC(n,k)`: the number of one-component tree-child networks with `n` labelled
leaves, summed over every number `k` of reticulations.

Source: M. Fuchs, G.-R. Yu and L. Zhang, "On the asymptotic growth of the number of tree-child
networks", *European Journal of Combinatorics* 93 (2021), 103278,
https://doi.org/10.1016/j.ejc.2020.103278; arXiv:2003.08049, Section 6. -/
def oneComponentTotal (n : ℕ) : ℕ := ∑' k, oneComponentCount n k

/-- `TC(n) = ∑ₖ TC(n,k)`: the number of tree-child networks with `n` labelled leaves, summed over
every number `k` of reticulations (`leafLabelledCount`).

Source: M. Fuchs, G.-R. Yu and L. Zhang, "On the asymptotic growth of the number of tree-child
networks", *European Journal of Combinatorics* 93 (2021), 103278,
https://doi.org/10.1016/j.ejc.2020.103278; arXiv:2003.08049, Section 1. -/
def treeChildTotal (n : ℕ) : ℕ := ∑' k, leafLabelledCount n k

/-- `1-TĈ(N)`: the number of one-component tree-child networks whose `N` non-root vertices are
bijectively labelled, counted once per adjacency relation on the root and the `N` labelled
vertices.

Source: M. Fuchs, G.-R. Yu and L. Zhang, "On the asymptotic growth of the number of tree-child
networks", *European Journal of Combinatorics* 93 (2021), 103278,
https://doi.org/10.1016/j.ejc.2020.103278; arXiv:2003.08049, Section 6. -/
def oneComponentNodeLabelledCount (N : ℕ) : ℕ :=
  Nat.card {G : Digraph (Option (Fin N)) // IsTreeChild N G ∧ IsOneComponent N G}

/-- **Asymptotic count of one-component tree-child networks** (Fuchs, Yu and Zhang).

* *Exact formula* (Cardona and Zhang): for $0 \le k \le n - 1$,
  $1\text{-}\mathrm{TC}_{n,k} = \binom{n}{k}\frac{(2n-2)!}{2^{n-1}(n-k-1)!}$, and
  $1\text{-}\mathrm{TC}_{n,k} = 0$ for $k \ge n$, so that $1\text{-}\mathrm{TC}_n$ is the sum over
  $0 \le k \le n - 1$.
* *Leaf-labelled asymptotics:* as $n \to \infty$,
  $1\text{-}\mathrm{TC}_n \sim \frac{1}{2\sqrt e}\, n^{-5/4} e^{2\sqrt n} (2/e^2)^n n^{2n}$.
* *Node-labelled count:* for odd $N$,
  $1\text{-}\widehat{\mathrm{TC}}_N = \sum_{n=\lceil (N+3)/4\rceil}^{(N+1)/2}\binom{N}{n}(N-n)!\;
  1\text{-}\mathrm{TC}_{n,(N+1)/2-n}$ (the natural-number quotient `(N + 6) / 4` is
  $\lceil (N+3)/4\rceil$), and as $N \to \infty$ through odd integers
  $1\text{-}\widehat{\mathrm{TC}}_N \sim 2^{9/8} e^{-1/32} N^{-7/8}
  \exp\bigl((2N)^{3/4}/2 + \sqrt{2N}/16 - 3(2N)^{1/4}/64\bigr)(1/(2e^5))^{N/4} N^{5N/4}$.
* *Comparison:* the leaf-labelled count of all tree-child networks satisfies
  $\mathrm{TC}_n = \Theta\bigl(n^{-2/3} e^{a_1 (3n)^{1/3}} (12/e^2)^n n^{2n}\bigr)$, with $a_1$
  the largest real zero of the Airy function; the one-component class shares the factor $n^{2n}$
  but has the smaller exponential rate $2/e^2$ and the stretched exponential $e^{2\sqrt n}$.

The Airy function `Ai` is specified, as in `TreeChildNetworkGrowth`, by `Ai'' = x Ai` and
its standard initial values `Ai(0) = 1/(3^(2/3) Γ(2/3))`, `Ai'(0) = -1/(3^(1/3) Γ(1/3))`; `ha₁`
says that `a₁` is its largest real zero. The source credits the exact formula to Cardona and
Zhang and states it for $0 \le k \le n - 1$; its vanishing for $k \ge n$ is what the source's
expression of $1\text{-}\mathrm{TC}_n$ as the sum over $k \le n - 1$ uses.

Sources: M. Fuchs, G.-R. Yu and L. Zhang, "On the asymptotic growth of the number of tree-child
networks", *European Journal of Combinatorics* 93 (2021), 103278,
https://doi.org/10.1016/j.ejc.2020.103278; arXiv:2003.08049, Theorem 1, Definition 3,
Theorem 2 (after G. Cardona and L. Zhang, "Counting and enumerating tree-child networks and their
subclasses", *Journal of Computer and System Sciences* 114 (2020), 84–104), Theorem 3, eq. (23)
and Theorem 4. Airy initial values: NIST Digital Library of Mathematical Functions, §9.2,
https://dlmf.nist.gov/9.2. -/
public theorem_wanted oneComponentTreeChild_count
    (Ai : ℝ → ℝ)
    (hAi : ∀ x, HasDerivAt Ai (deriv Ai x) x)
    (hAiODE : ∀ x, HasDerivAt (deriv Ai) (x * Ai x) x)
    (hAiZero : Ai 0 = 1 / ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)))
    (hAiDerivZero : deriv Ai 0 = -1 / ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3)))
    (a₁ : ℝ) (ha₁ : IsGreatest {x : ℝ | Ai x = 0} a₁) :
    (∀ n k : ℕ, k ≤ n - 1 → 1 ≤ n →
      (oneComponentCount n k : ℝ) =
        (n.choose k : ℝ) * ((2 * n - 2).factorial : ℝ) /
          ((2 : ℝ) ^ (n - 1) * ((n - k - 1).factorial : ℝ))) ∧
    (∀ n k : ℕ, n ≤ k → oneComponentCount n k = 0) ∧
    (fun n : ℕ ↦ (oneComponentTotal n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ 1 / (2 * Real.sqrt (Real.exp 1)) * (n : ℝ) ^ (-(5 / 4 : ℝ)) *
        Real.exp (2 * Real.sqrt n) * (2 / Real.exp 2) ^ n * (n : ℝ) ^ (2 * n)) ∧
    (∀ N : ℕ, Odd N →
      oneComponentNodeLabelledCount N =
        ∑ n ∈ Finset.Icc ((N + 6) / 4) ((N + 1) / 2),
          N.choose n * (N - n).factorial * oneComponentCount n ((N + 1) / 2 - n)) ∧
    (fun m : ℕ ↦ (oneComponentNodeLabelledCount (2 * m + 1) : ℝ)) ~[atTop]
      (fun m : ℕ ↦
        let N : ℝ := ((2 * m + 1 : ℕ) : ℝ)
        (2 : ℝ) ^ (9 / 8 : ℝ) * Real.exp (-(1 / 32)) * N ^ (-(7 / 8 : ℝ)) *
          Real.exp ((2 * N) ^ (3 / 4 : ℝ) / 2 + Real.sqrt (2 * N) / 16 -
            3 * (2 * N) ^ (1 / 4 : ℝ) / 64) *
          (1 / (2 * Real.exp 5)) ^ (N / 4) * N ^ (5 * N / 4)) ∧
    (fun n : ℕ ↦ (treeChildTotal n : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (a₁ * (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) *
        (12 / Real.exp 2) ^ n * (n : ℝ) ^ (2 * n))

end

end WantedExt.Biology.OneComponentTreeChildCountWanted
