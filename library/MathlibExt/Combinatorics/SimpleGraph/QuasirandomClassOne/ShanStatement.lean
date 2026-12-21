/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family

/-!
# One-factorizations of regular lower-regular graphs (statement)

The graph case of Theorem 3.3 of S. Shan, *Chromatic index of dense quasirandom graphs*,
J. Combin. Theory Ser. B 157 (2022), 429–450, stated as a `Prop`. A graph is a finite set of
two-element vertex sets.

## Main definitions

* `ShanThm33Statement`: every regular lower $(p, \varepsilon)$-regular graph of even order with
  linear degree is $1$-factorizable.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-- **One-factorizations of regular lower-regular graphs.** For all
$0 < \alpha \le p < 1$, for all sufficiently small $\eta > 0$, for all
$0 < \varepsilon \le \eta$ and for all sufficiently large $N$ the following holds. Let $V$ be a
finite set with $|V| = N$, $N$ even, and let $G$ be a graph on $V$ (a set of two-element subsets
of $V$) that is lower $(p, \varepsilon)$-regular: $e_G(S, T) \ge (p - \varepsilon)|S||T|$ for
all disjoint $S, T \subseteq V$ with $|S|, |T| \ge \varepsilon N$, where $e_G(S, T)$ counts the
edges of $G$ between $S$ and $T$. If $G$ is $d$-regular with $2 \le d \le N - 2$ and
$d \ge \alpha N$, then $G$ admits a proper edge colouring with $d$ colours, so $G$ is
$1$-factorizable and $\chi'(G) = d$.

In the notation of the source the hierarchy is
$0 < 1/N_0 \ll \varepsilon \le \eta \ll \alpha \le p < 1$ with $N \ge N_0$. Shan's theorem is
about star-multigraphs on $2n$ vertices that are regular and lower $(p, \varepsilon)$-regular, with
multi-centre $x$, $2 \le |N_G(x)| \le 2n - 2$, $e_G(x, v) \le \eta n$ for all $v$, and
$\delta(G) \ge 2 \alpha n$. A graph is a star-multigraph in which every vertex is a
multi-centre; for it $|N_G(x)| = d$, and $e_G(x, v) \le 1 \le \eta n$ holds once $n \ge 1/\eta$,
so that hypothesis is dropped here.

Source: [S. Shan, *Chromatic index of dense quasirandom graphs* (Theorem 3.3, p. 440, graph
case)][shan2022chromatic]. -/
def ShanThm33Statement : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ioc (0 : ℝ) p, ∀ᶠ η in 𝓝[>] (0 : ℝ),
  ∀ ε ∈ Set.Ioc (0 : ℝ) η, ∀ᶠ N in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = N → Even N →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) → IsLowerRegGraphOn univ G p ε →
  ∀ d : ℕ, (∀ v, degree G v = d) → 2 ≤ d → d + 2 ≤ N → α * N ≤ d →
    EdgeColorable G d

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
