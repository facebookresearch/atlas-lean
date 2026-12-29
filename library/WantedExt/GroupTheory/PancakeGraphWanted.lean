/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import WantedExt.GraphTheory.AMR11Problem33Wanted

/-!
# The pancake graph and the pancake number

The $k$-prefix reversal $r_k$ reverses the first $k$ of the positions $1, \dots, n$. The pancake
graph $P_n$ is the Cayley graph of the symmetric group $S_n$ for the generating set
$\{r_2, \dots, r_n\}$, and the pancake number $f(n)$ is its diameter. `pancakeGraph` states
$P_n$ as an $(n - 1)$-regular Cayley graph (`RegularCayleyGraph`) together with $f(n)$; its
construction is wanted, since it needs the facts that $r_2, \dots, r_n$ are $n - 1$ distinct
permutations, closed under inverses, different from the identity and generating $S_n$.

## References

* [W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by prefix reversal*][gates1979prefix]
-/

@[expose] public section

namespace WantedExt.GroupTheory.PancakeGraph

open MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33 (RegularCayleyGraph)

/-- **Prefix reversal.** For natural numbers $k \le n$, the $k$-prefix reversal $r_k$ is the
involution of the positions $1, \dots, n$ that reverses the first $k$ of them and fixes the
remaining $n - k$: $r_k(i) = k + 1 - i$ for $1 \le i \le k$ and $r_k(i) = i$ for
$k < i \le n$. Here $r_k$ lies in the symmetric group $S_n$ of permutations of `Fin n`, whose
element $i - 1$ is the position $i$.

Source: [W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by prefix reversal* (§2,
p. 48)][gates1979prefix], which reverses a prefix of a permutation written as a word; the
permutation $r_k$ and its formula are derived here. -/
def prefixReversal {n : ℕ} (k : Fin (n + 1)) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm
    (fun i => if h : (i : ℕ) < k then ⟨k - 1 - i, by have := k.isLt; omega⟩ else i)
    (fun i => by
      by_cases h : (i : ℕ) < k
      · have h' : (k : ℕ) - 1 - i < k := by omega
        ext
        simp only [h, h', ↓reduceDIte]
        omega
      · simp only [h, ↓reduceDIte])

/-- **Pancake generating set.** For a natural number $n$, the set
$S_{\mathrm{pan}} = \{r_2, r_3, \dots, r_n\}$ of the $k$-prefix reversals $r_k \in S_n$ with
$2 \le k \le n$.

Source: derived here from the prefix reversals of [W. H. Gates and C. H. Papadimitriou, *Bounds
for sorting by prefix reversal* (§2, p. 48)][gates1979prefix]. -/
def pancakeGenerators (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (Finset.univ.filter fun k : Fin (n + 1) => 2 ≤ (k : ℕ)).image prefixReversal

/-- **Pancake Cayley graph and pancake number.** For $n \ge 2$, the pancake graph
$P_n = \mathrm{Cay}(S_n, S_{\mathrm{pan}})$ is the $(n - 1)$-regular Cayley graph on the
symmetric group $S_n$ whose generating set is the set $S_{\mathrm{pan}} = \{r_2, \dots, r_n\}$
of the $k$-prefix reversals $r_k$ with $2 \le k \le n$: $S_{\mathrm{pan}}$ is closed under
inverses, does not contain the identity, generates $S_n$ (every permutation is the product of a
finite, possibly empty, list of elements of $S_{\mathrm{pan}}$) and has exactly $n - 1$
elements. The $n$-th pancake number $f(n) = \mathrm{diam}(P_n)$ is the largest distance between
two vertices of the graph on $S_n$ in which $\sigma \ne \tau$ are adjacent when $\tau = \sigma s$
or $\sigma = \tau s$ for some $s \in S_{\mathrm{pan}}$, where $(\sigma s)(i) = \sigma(s(i))$.
Only $n \ge 2$ is considered; the statement does not use this hypothesis.

Source: [W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by prefix reversal* (§2,
p. 48)][gates1979prefix] defines $f(n)$ as the largest, over the permutations $\pi \in S_n$
written as words, of the least number of prefix reversals that transform $\pi$ into the
identity, and the argument of its §1 (pp. 47–48) sorts every permutation by prefix reversals.
The source does not prove that $S_{\mathrm{pan}}$ is closed under inverses, omits the identity
or has $n - 1$ elements, and does not define Cayley graphs, $P_n$ or its diameter. -/
public def_wanted pancakeGraph (n : ℕ) (_hn : 2 ≤ n) :
    {p : RegularCayleyGraph (Equiv.Perm (Fin n)) (n - 1) × ℕ //
      p.1.gen = pancakeGenerators n ∧
        p.2 = (SimpleGraph.mulCayley (p.1.gen : Set (Equiv.Perm (Fin n)))).diam}

end WantedExt.GroupTheory.PancakeGraph
