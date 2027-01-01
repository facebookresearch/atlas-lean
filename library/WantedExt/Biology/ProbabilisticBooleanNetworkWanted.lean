/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Algorithms.Lean.TimeM
public import Domains.Biology.Dynamics.AttractorsReachability
public import Mathlib.InformationTheory.Hamming
public import MathlibExt.Probability.FiniteMarkovChainConvergence
public import MathlibExt.Probability.MarkovChain.InhomogeneousPathSums

/-!
# The Markov chain of a probabilistic Boolean network

The target uses finite path probabilities for the Markov property and row vectors for laws.
-/

public section

namespace ProbabilisticBooleanNetwork

open Cslib.Algorithms.Lean (TimeM)
open Filter Matrix Topology
open MathlibExt.Probability.InhomogeneousPathSums (pathWeight)
open WantedExt.Biology.AttractorsReachabilityWanted (IsAttractor IsTransient)

/-- **Markov chain of a probabilistic Boolean network.** The claim attributed to Xiao on the
roadmap concerns $r$ synchronous maps $f_k$ on the $n$-bit states, with positive selection
weights $c_k$ summing to one and $0 \le p < 1$. At each step draw a fresh index of law $c$
and an independent mask of independent Bernoulli $p$ bits. A zero mask applies the selected
map; any other mask flips just its indicated bits instead.

For every initial probability vector, the claim is that all finite path probabilities are
those of the homogeneous chain with row-stochastic matrix $T=B+D$, where
$B(s,w)=(1-p)^n\sum_{k:f_k(s)=w} c_k$ and, for Hamming distance $d$,
$D(s,w)=p^d(1-p)^{n-d}$ off the diagonal and zero on it. There are at most $n$ different
off-diagonal values of $D$ and at most $r2^n$ nonzeros in $B$.

The assembly bound uses our own cost convention. The target asks for a list of row, column
and weight triples representing $B$ within $(5n+3)r2^n$ operations, hence $O(nr2^n)$ for
$n \ge 1$. A matrix entry is the sum of weights at that coordinate; the list may contain
repeats. We charge one tick per bit read (including a map output query), bit write, weight
lookup, scalar arithmetic operation and record emission. Enumeration of the state-index pairs
and loop control are free.

For $r=1$ and $p=0$ the claim is that each state reaches exactly one attractor (a cycle,
including a fixed point). A probability vector constant on each cycle and zero outside the
cycles is stationary. The stationary probability vector is unique exactly when the attractor
is unique. There is a common stationary limit from all initial laws exactly when the only
attractor is a singleton fixed point.

For $p>0$ the claim is that all off-diagonal transitions are positive, the chain is
irreducible and its stationary probability vector is unique. For $n \ge 2$ it is primitive
(irreducible and aperiodic) and every initial law converges to that vector. For $n=1$ the
single negation map has period two: precisely the even times allow a return.

Source: [Y. Xiao, *A tutorial on analysis and simulation of Boolean gene regulatory network
models* (§2, Definitions 1–4 and Remark 1; §3.1, (5)–(8) and Definitions 5–6)][xiao2009tutorial]
(not read; unverified). For the model: [I. Shmulevich, E. R. Dougherty, S. Kim and W. Zhang,
*Probabilistic Boolean networks: a rule-based uncertainty model for gene regulatory networks*
(pp. 261–274)][shmulevich2002pbn] (not read; unverified). -/
theorem_wanted markovChain {n r : ℕ} (f : Fin r → (Fin n → Bool) → Fin n → Bool)
    (c : Fin r → ℝ) (p : ℝ) (hc : ∀ k, 0 < c k) (hsum : ∑ k, c k = 1)
    (hp : 0 ≤ p) (hp' : p < 1) :
    let S := Fin n → Bool
    let B : Matrix S S ℝ := Matrix.of fun s w =>
      (1 - p) ^ n * ∑ k, if f k s = w then c k else 0
    let D : Matrix S S ℝ := Matrix.of fun s w =>
      if s = w then 0 else p ^ hammingDist s w * (1 - p) ^ (n - hammingDist s w)
    let T := B + D
    let isLaw (μ : S → ℝ) := (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1
    let stationary (π : S → ℝ) := isLaw π ∧ π ᵥ* T = π
    let converges (π : S → ℝ) := ∀ μ, isLaw μ →
      ∀ s, Tendsto (fun t : ℕ => (μ ᵥ* T ^ t) s) atTop (𝓝 (π s))
    let step (s : S) (k : Fin r) (γ : S) : S :=
      if γ = (fun _ => false) then f k s else fun i => s i ^^ γ i
    let draw (k : Fin r) (γ : S) := c k * ∏ i, if γ i then p else 1 - p
    let assemble : TimeM ℕ (List (Vector Bool n × Vector Bool n × ℝ)) :=
      (Finset.univ : Finset (S × Fin r)).toList.mapM fun (s, k) => do
        let row ← Vector.ofFnM fun i => do TimeM.tick 2; pure (s i)
        let col ← Vector.ofFnM fun i => do TimeM.tick 2; pure (f k s i)
        TimeM.tick 2
        let q := 1 - p
        let weight ← (List.range n).foldlM (fun a _ => do TimeM.tick 1; pure (a * q)) (c k)
        TimeM.tick 1
        pure (row, col, weight)
    T ∈ rowStochastic ℝ S ∧
    (∀ μ, isLaw μ → ∀ (m : ℕ) (x : Fin (m + 1) → S),
      μ (x 0) * (∑ u : Fin m → Fin r × S, ∏ t : Fin m,
        if step (x t.castSucc) (u t).1 (u t).2 = x t.succ then draw (u t).1 (u t).2 else 0) =
          pathWeight μ (fun _ => T) m x) ∧
    {a : S × S | B a.1 a.2 ≠ 0}.ncard ≤ r * 2 ^ n ∧
    (∀ s w : S, (assemble.ret.map fun e =>
      if e.1 = Vector.ofFn s ∧ e.2.1 = Vector.ofFn w then e.2.2 else 0).sum = B s w) ∧
    assemble.time ≤ (5 * n + 3) * r * 2 ^ n ∧
    ((fun a : S × S => D a.1 a.2) '' {a | a.1 ≠ a.2}).ncard ≤ n ∧
    (r = 1 → p = 0 → ∀ k : Fin r,
      let edge (s w : S) := f k s = w
      let attractor := IsAttractor edge
      (∀ s, ∃! A, attractor A ∧ ∃ t : ℕ, (f k)^[t] s ∈ A) ∧
      (∀ π, isLaw π → (∀ A, attractor A → ∀ s ∈ A, ∀ w ∈ A, π s = π w) →
        (∀ s, IsTransient edge s → π s = 0) → stationary π) ∧
      ((∃! π, stationary π) ↔ ∃! A, attractor A) ∧
      ((∃ π, stationary π ∧ converges π) ↔ ∃ s, f k s = s ∧ ∀ A, attractor A ↔ A = {s})) ∧
    (0 < p → (∀ s w, s ≠ w → 0 < T s w) ∧ T.IsIrreducible ∧ (∃! π, stationary π) ∧
      (2 ≤ n → T.IsPrimitive ∧ ∀ π, stationary π → converges π) ∧
      (n = 1 → r = 1 → (∀ k s i, f k s i = !(s i)) →
        ∀ s (t : ℕ), 0 < (T ^ t) s s ↔ Even t))

end ProbabilisticBooleanNetwork
