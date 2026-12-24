/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.LovaszThetaWeighted
public import MathlibExt.Combinatorics.SimpleGraph.PerfectGraph
public import MathlibExt.Computability.SemialgebraicInstance

/-!
# Lovász theta semidefinite optimization on perfect graphs

For a finite graph `G` on `n ≥ 1` vertices with nonnegative integer vertex weights `w`, the weighted
theta number `ϑ(G, w)` (`LovaszTheta.weightedTheta`) is attained on the theta body and is the
common optimal value of its primal and dual semidefinite programs (`weightedTheta_eq_sdp`), which
are strictly feasible (`LovaszTheta.isThetaPrimalFeasible_smul_one`,
`LovaszTheta.posDef_sub_sqrtWeightMatrix`); it can be computed to additive accuracy `2⁻ᵏ` in
polynomial time (`exists_isPolyTime_weightedTheta_approx`). On perfect graphs
`α(G, w) = ϑ(G, w) = χ̄(G, w)` (`weightedIndepNum_eq_weightedTheta_of_isPerfect`), and a
maximum-weight stable set, a maximum-weight clique and a minimum weighted coloring can be found in
polynomial time (`exists_isPolyTime_maxWeightIndepSet_of_isPerfect`,
`exists_isPolyTime_maxWeightClique_of_isPerfect`,
`exists_isPolyTime_minWeightColoring_of_isPerfect`).

Polynomial time is `MetaMathlibExt.ComplexityTheory.IsPolyTime`, for multi-stack Turing machines
on the canonical bitstring encodings. An instance is a vertex count `n`, an edge list of pairs of
vertices below `n` (the graph `Cslib.Complexity.Karp.edgeGraph`, symmetrized, loops dropped) and a
list of `n` vertex weights; natural numbers are encoded in binary. Its encoding length is at least
`n`, and for an edge list without repeated pairs it is bounded by a polynomial in `n` and
`log (1 + max w)`, so polynomial time in it is polynomial time in `n` and `log (1 + max w)`.

## References

* M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1988 (2nd corrected ed. 1993); read in the first edition, §9.3,
  Theorem (9.3.12), Corollary (9.3.28), Theorem (9.3.30), Corollaries (9.3.32)–(9.3.33), and
  §9.2, Theorem (9.2.4), and §9.4, (9.4.1)–(9.4.3), the proof of (9.4.3) and Corollary (9.4.8),
  as numbered there.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.LovaszThetaPerfectOptimizationWanted

open MathlibExt.Combinatorics.SimpleGraph.LovaszTheta
open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)
open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)

/-- **Primal–dual semidefinite formulation of the weighted theta number.** Let $G$ be a graph on
a nonempty finite vertex set and $w$ nonnegative integer vertex weights. Then
$\vartheta(G, w)$ is the maximum of $w^\top x$ over the theta body $\mathrm{TH}(G)$, the maximum
of $\langle J_w, X \rangle$ over the positive semidefinite $X$ with $\operatorname{tr}(X) = 1$
and $X_{uv} = 0$ on the edges (`LovaszTheta.thetaPrimalValues`), and the minimum of $t$ over the
symmetric $Z$ with $tI - Z \succeq 0$, $Z_{vv} = w_v$ and $Z_{uv} = \sqrt{w_u w_v}$ at distinct
nonadjacent $u, v$ (`LovaszTheta.thetaDualValues`): all three are attained, with the common value
$\vartheta(G, w)$.

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, Theorem (9.3.12) with (9.3.5), (9.3.9)
and (9.3.10), as numbered there, which states it for real weights $w \ge 0$. -/
public theorem_wanted weightedTheta_eq_sdp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (w : V → ℕ) :
    IsGreatest ((fun x : V → ℝ => ∑ v, (w v : ℝ) * x v) '' th G) (weightedTheta G w) ∧
      IsGreatest (thetaPrimalValues G w) (weightedTheta G w) ∧
      IsLeast (thetaDualValues G w) (weightedTheta G w)

/-- **The weighted theta number is computable in polynomial time.** There is a polynomial-time
function that, given a graph on $n \ge 1$ vertices by an edge list of pairs of vertices below $n$
(`Cslib.Complexity.Karp.edgeGraph`), a list of its $n$ nonnegative integer vertex weights $w$,
and a natural number $k$ written in unary (the list of $k$ copies of `true`), returns a rational
number within $2^{-k}$ of $\vartheta(G, w)$. The encoding length of the input is at least $n$ and
at least $k$, and for an edge list without repeated pairs it is bounded by a polynomial in $n$,
$\log(1 + \max_v w_v)$ and $k$; so this is computing $\vartheta(G, w)$ to any additive accuracy
$\varepsilon = 2^{-k}$, and hence to any $\varepsilon > 0$, in time polynomial in $n$,
$\log(1 + \max_v w_v)$ and $\log(1/\varepsilon)$.

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, Theorem (9.3.30), its proof and Remark
(9.3.31), as numbered there. -/
public theorem_wanted exists_isPolyTime_weightedTheta_approx :
    ∃ f : (ℕ × List (ℕ × ℕ) × List ℕ) × List Bool → ℚ, IsPolyTime f ∧
      ∀ (n : ℕ) (es : List (ℕ × ℕ)) (ws : List ℕ) (k : ℕ), 1 ≤ n →
        (∀ e ∈ es, e.1 < n ∧ e.2 < n) → ws.length = n →
        |(f ((n, es, ws), List.replicate k true) : ℝ) -
          weightedTheta (edgeGraph n es) (fun i => ws.getD i 0)| ≤ 1 / 2 ^ k

/-- **Theta on perfect graphs.** Let $G$ be a perfect graph on a nonempty finite vertex set and
$w$ nonnegative integer vertex weights. Then $\alpha(G, w) = \vartheta(G, w) = \bar\chi(G, w)$:
the largest weight of a stable set, the weighted theta number and the least number of cliques,
counted with multiplicity, covering each vertex $v$ at least $w_v$ times.

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, Corollary (9.3.28) with (9.3.5), and
Theorem (9.2.4)(v) and the proof of Theorem (9.4.3), as numbered there. -/
public theorem_wanted weightedIndepNum_eq_weightedTheta_of_isPerfect {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} (hG : IsPerfect G) (w : V → ℕ) :
    (weightedIndepNum G w : ℝ) = weightedTheta G w ∧
      weightedTheta G w = weightedCliqueCoverNum G w

/-- **Maximum-weight stable sets in perfect graphs in polynomial time.** There is a
polynomial-time function that, given a perfect graph on $n \ge 1$ vertices by an edge list of
pairs of vertices below $n$ (`Cslib.Complexity.Karp.edgeGraph`) and a list of its $n$
nonnegative integer vertex weights $w$, returns a list of vertices below $n$ forming a stable set
of largest weight $\alpha(G, w)$.

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, Corollary (9.3.32), as numbered there,
with its weighted stable set problem asking for a stable set of largest weight. -/
public theorem_wanted exists_isPolyTime_maxWeightIndepSet_of_isPerfect :
    ∃ f : ℕ × List (ℕ × ℕ) × List ℕ → List ℕ, IsPolyTime f ∧
      ∀ (n : ℕ) (es : List (ℕ × ℕ)) (ws : List ℕ), 1 ≤ n →
        (∀ e ∈ es, e.1 < n ∧ e.2 < n) → ws.length = n → IsPerfect (edgeGraph n es) →
        (∀ i ∈ f (n, es, ws), i < n) ∧
          (edgeGraph n es).IsIndepSet {v : Fin n | (v : ℕ) ∈ f (n, es, ws)} ∧
          ∑ v ∈ Finset.univ.filter (fun v : Fin n => (v : ℕ) ∈ f (n, es, ws)), ws.getD v 0 =
            weightedIndepNum (edgeGraph n es) (fun i => ws.getD i 0)

/-- **Maximum-weight cliques in perfect graphs in polynomial time.** There is a polynomial-time
function that, given a perfect graph on $n \ge 1$ vertices by an edge list of pairs of vertices
below $n$ (`Cslib.Complexity.Karp.edgeGraph`) and a list of its $n$ nonnegative integer vertex
weights $w$, returns a list of vertices below $n$ forming a clique of largest weight
$\omega(G, w)$.

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, Corollary (9.3.33), as numbered
there. -/
public theorem_wanted exists_isPolyTime_maxWeightClique_of_isPerfect :
    ∃ f : ℕ × List (ℕ × ℕ) × List ℕ → List ℕ, IsPolyTime f ∧
      ∀ (n : ℕ) (es : List (ℕ × ℕ)) (ws : List ℕ), 1 ≤ n →
        (∀ e ∈ es, e.1 < n ∧ e.2 < n) → ws.length = n → IsPerfect (edgeGraph n es) →
        (∀ i ∈ f (n, es, ws), i < n) ∧
          (edgeGraph n es).IsClique {v : Fin n | (v : ℕ) ∈ f (n, es, ws)} ∧
          ∑ v ∈ Finset.univ.filter (fun v : Fin n => (v : ℕ) ∈ f (n, es, ws)), ws.getD v 0 =
            weightedCliqueNum (edgeGraph n es) (fun i => ws.getD i 0)

/-- **Minimum weighted colorings of perfect graphs in polynomial time.** There is a
polynomial-time function that, given a perfect graph on $n \ge 1$ vertices by an edge list of
pairs of vertices below $n$ (`Cslib.Complexity.Karp.edgeGraph`) and a list of its $n$
nonnegative integer vertex weights $w$, returns a list of pairs $(S_i, \lambda_i)$ of stable sets
of vertices below $n$ and nonnegative integers such that every vertex $v$ lies in sets $S_i$ of
total multiplicity at least $w_v$ and $\sum_i \lambda_i = \chi(G, w)$, the weighted chromatic
number. With all weights $1$ this is a minimum coloring.

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, problem (9.4.1) and Corollary (9.4.8)
(p. 298), as numbered there. -/
public theorem_wanted exists_isPolyTime_minWeightColoring_of_isPerfect :
    ∃ f : ℕ × List (ℕ × ℕ) × List ℕ → List (List ℕ × ℕ), IsPolyTime f ∧
      ∀ (n : ℕ) (es : List (ℕ × ℕ)) (ws : List ℕ), 1 ≤ n →
        (∀ e ∈ es, e.1 < n ∧ e.2 < n) → ws.length = n → IsPerfect (edgeGraph n es) →
        (∀ p ∈ f (n, es, ws), (∀ i ∈ p.1, i < n) ∧
            (edgeGraph n es).IsIndepSet {v : Fin n | (v : ℕ) ∈ p.1}) ∧
          (∀ v : Fin n, ws.getD v 0 ≤
            (((f (n, es, ws)).filter fun p => decide ((v : ℕ) ∈ p.1)).map Prod.snd).sum) ∧
          ((f (n, es, ws)).map Prod.snd).sum =
            weightedChromaticNumber (edgeGraph n es) (fun i => ws.getD i 0)

end MathlibExt.Combinatorics.SimpleGraph.LovaszThetaPerfectOptimizationWanted
