/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Card
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Nonadaptive PCPs for promise problems

`PromisePCP` uses the nonadaptive query and verdict format of `Cslib.Complexity.Classes.PCP`
with asymptotic resource bounds, perfect completeness and soundness at most one half.
-/

namespace Cslib.Complexity.Classes

open MetaMathlibExt.ComplexityTheory

/-- **Promise class PCP.** For $r,q : \mathbb{N} \to \mathbb{N}$, $\mathrm{PromisePCP}(r,q)$
consists of disjoint pairs $(Y,N)$ of sets of bitstrings admitting the following verifier.
On input $x$ of length $n$, it draws a uniform string $\rho$ of $m(n)$ bits. The map
$x \mapsto m(|x|)$ is polynomial-time computable, and $m(n)$ is bounded for every $n$ by a
polynomial in $n$ with natural coefficients. A polynomial-time map $Q(x,\rho)$ lists natural
numbers indexing a proof $\pi : \mathbb{N} \to \{0,1\}$. A polynomial-time Boolean map takes
$x$, $\rho$ and the proof bits in list order and returns the verdict. Time is measured with
the canonical bitstring encodings. For some natural constants $c,d$ and all sufficiently large
$n$, $m(n) \le c r(n)$ and the list has length at most $d q(n)$ for every such input and coin
string, counting repetitions.

For each $x \in Y$ some single proof is accepted on every coin string. For each $x \in N$
every proof is accepted on at most half the coin strings. There is one coin string when
$m(n)=0$. Outside $Y \cup N$ the verdict is unrestricted.

Source: ATLAS roadmap, *Promise class PCP(r, q)* (page `af_0711c5961436a9bb3853fca6`,
definition, lines 3–7). -/
@[expose] public def PromisePCP (r q : ℕ → ℕ) : Set (Set (List Bool) × Set (List Bool)) :=
  {P | Disjoint P.1 P.2 ∧
    ∃ m : ℕ → ℕ, IsPolyTime (fun x : List Bool => m x.length) ∧
      (∃ p : Polynomial ℕ, ∀ n, m n ≤ p.eval n) ∧
    ∃ queries : List Bool × List Bool → List ℕ,
    ∃ verdict : List Bool × List Bool × List Bool → Bool,
      IsPolyTime queries ∧ IsPolyTime verdict ∧
      (∃ c d n₀ : ℕ, ∀ x : List Bool, n₀ ≤ x.length →
        m x.length ≤ c * r x.length ∧ ∀ ρ : Fin (m x.length) → Bool,
          (queries (x, List.ofFn ρ)).length ≤ d * q x.length) ∧
      ∀ x : List Bool,
        let accepts (π : ℕ → Bool) (ρ : Fin (m x.length) → Bool) :=
          verdict (x, List.ofFn ρ, (queries (x, List.ofFn ρ)).map π) = true
        (x ∈ P.1 → ∃ π, ∀ ρ, accepts π ρ) ∧
        (x ∈ P.2 → ∀ π, 2 * Set.ncard {ρ | accepts π ρ} ≤ 2 ^ m x.length)}

end Cslib.Complexity.Classes
