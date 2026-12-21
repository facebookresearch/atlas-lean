/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family

/-!
# Statements for vertex absorption (Section 7)

`Prop`-valued statements of the results of Section 7 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698), numbered as in arXiv v2. A linear multi-hypergraph is an
indexed family `(E, s)`, `U = nearFullVerts E s ε` and `G' = nearFullGraph E s ε`. The
hierarchy $0 < 1/n_0 \ll \xi \ll \kappa \ll \gamma \ll \rho, \varepsilon \ll 1$ binds
$(\rho, \varepsilon)$ jointly by a product filter, then $\gamma$, $\kappa$, $\xi$ and $n$.

## Main definitions

* `Obs73Statement`, `Lemma76Statement`, `Lemma77Statement`, `Obs78Statement`,
  `Obs79Statement`, `Lemma711Statement`, `Lemma712Statement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Observation 7.3** (robustness of absorbers). Let
$\rho, \gamma, \xi, \varepsilon \in (0, 1)$, let $H$ be a linear multi-hypergraph
$H = (E_i)_{i \in s}$ on a finite vertex set $V$ (a family of subsets of $V$ indexed by a finite
set $s$ with $|E_i \cap E_j| \le 1$ for distinct $i, j \in s$) with $n = |V|$, let
$\mathcal V$ be a family of subsets of $V$, and let $R$ be a
$(\rho, \gamma, \xi, \varepsilon)$-absorber for $\mathcal V$. Then $R$ is a
$(\rho, \gamma', \xi, \varepsilon)$-absorber for $\mathcal V$ for every $\gamma'$ with
$\gamma < \gamma' < 1$, and for every real $\alpha$, every $R' \subseteq R$ such that every
vertex lies in at most $\alpha n$ members of $R \setminus R'$ is a
$(\rho, \gamma + \alpha, \xi, \varepsilon)$-absorber for $\mathcal V$.

Here $G = H^{(2)}$ is the graph of
the two-vertex edges of $H$, $U = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$, and $G'$ is the
set of edges of $G$ that meet $U$. A set $R$ of two-element
sets is a $(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of vertex sets
(Definition 7.2) if $R \subseteq G'$; for every $X \in \mathcal V$ and every vertex $v$,
$\bigl| |N_R(v) \cap X| - \rho |N_{G'}(v) \cap X| \bigr| \le \gamma n$ and
$\bigl| |N_R(v) \setminus X| - \rho |N_{G'}(v) \setminus X| \bigr| \le \gamma n$, where
$N_R(v) = \{u : \{u, v\} \in R\}$; and for all disjoint $S, T \subseteq V$ with
$|S|, |T| \ge \xi n$, $e_{G' \cap R}(S, T) \le \rho \, e_{G'}(S, T) + \xi |S| |T|$, where
$e_F(S, T)$ is the number of pairs $(x, y) \in S \times T$ with $\{x, y\} \in F$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 7.3)][kang2023efl]. -/
def Obs73Statement : Prop :=
  ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ (V : Type) [Fintype V] [DecidableEq V] (ι : Type)
    (E : ι → Finset V) (s : Finset ι) (𝒱 R : Finset (Finset V)), IsLinearFam E s →
    IsAbsorber E s 𝒱 R ρ γ ξ ε →
    (∀ γ', γ < γ' → γ' < 1 → IsAbsorber E s 𝒱 R ρ γ' ξ ε) ∧
    ∀ (α : ℝ) (R' : Finset (Finset V)), R' ⊆ R →
      (∀ v, (degree (R \ R') v : ℝ) ≤ α * Fintype.card V) →
      IsAbsorber E s 𝒱 R' ρ (γ + α) ξ ε

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 7.6** (absorption when $U$ is small). With the paper's
hierarchy $0 < 1/n_0 \ll \xi \ll \kappa \ll \gamma \ll \rho, \varepsilon \ll 1$, that is, for all
sufficiently small $\rho, \varepsilon > 0$ (jointly), then every sufficiently small $\gamma > 0$,
then every sufficiently small $\kappa > 0$, then every sufficiently small $\xi > 0$, and then every
sufficiently large $n$, the following holds. Let $H$ be a linear multi-hypergraph $H = (E_i)_{i \in
s}$ on a finite vertex set $V$ (a family of subsets of $V$ indexed by a finite set $s$ with $|E_i
\cap E_j| \le 1$ for distinct $i, j \in s$) with $|V| = n$, let $R \subseteq G$, let $k \le \kappa
n$ be a natural number, and let $N_1, \dots, N_k$ be edge-disjoint matchings in $H$ such that for
each $i$, $(H, N_i, R, \emptyset)$ is absorbable by pseudorandomness (Definition 7.5, (AB3)(i)): for
some $\mathcal V$ the common part below holds and $\bigl| |X \setminus V(N_i)| - \gamma |X| \bigr|
\le \kappa n$ for every $X \in \mathcal F(R)$ and for $X = U$ and $X = \emptyset$, where $\mathcal
F(R) = \{N_R(u) \cap U : u \in U\} \cup \{N_R(u) \setminus U : u \in U\}$. If $|U| \le n/100$, then
there are edge-disjoint matchings $N'_1, \dots, N'_k$ in $H$ with $N_i \subseteq N'_i$, every edge
of $N'_i \setminus N_i$ in $R$, and perfect coverage of $U$.

Here $G = H^{(2)}$ is the graph of the two-vertex edges of $H$, $U = \{v \in V : d_G(v) \ge (1 -
\varepsilon) n\}$, and $G'$ is the set of edges of $G$ that meet $U$. A matching is a set of indices
whose edges are pairwise disjoint, $V(N)$ is the union of the edges of $N$, and matchings are
edge-disjoint when their index sets are pairwise disjoint. For a matching $N$ and a set $S$, the
tuple $(H, N, R, S)$ satisfies the common part of absorbability (Definition 7.5) for a family
$\mathcal V$ if $S \subseteq U$, $R \subseteq G$, $U, V \in \mathcal V$, $R$ is a $(\rho, 10\gamma,
\xi, \varepsilon)$-absorber for $\mathcal V$, and no edge of $N$ lies in $R$. A set $R$ of
two-element sets is a $(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of
vertex sets (Definition 7.2) if $R \subseteq G'$; for every $X \in \mathcal V$ and every vertex $v$,
$\bigl| |N_R(v) \cap X| - \rho |N_{G'}(v) \cap X| \bigr| \le \gamma n$ and $\bigl| |N_R(v) \setminus
X| - \rho |N_{G'}(v) \setminus X| \bigr| \le \gamma n$, where $N_R(v) = \{u : \{u, v\} \in R\}$; and
for all disjoint $S, T \subseteq V$ with $|S|, |T| \ge \xi n$, $e_{G' \cap R}(S, T) \le \rho \,
e_{G'}(S, T) + \xi |S| |T|$, where $e_F(S, T)$ is the number of pairs $(x, y) \in S \times T$ with
$\{x, y\} \in F$. Matchings $N'_1, \dots, N'_k$ have perfect coverage of $U$ if each covers $U$, and
nearly-perfect coverage of $U$ with defects in $S$ if every vertex of $U$ is missed by at most one
$N'_i$ and each $N'_i$ misses at most one vertex of $U$, which then lies in $S$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 7.6)][kang2023efl]. -/
def Lemma76Statement : Prop :=
  ∀ᶠ ρε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ),
  ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s : Finset ι), IsLinearFam E s →
  ∀ R : Finset (Finset V), R ⊆ twoEdges E s →
  ∀ k : ℕ, (k : ℝ) ≤ κ * n → ∀ N : Fin k → Finset ι, IsMatchingSystem E s N →
    (∀ i, AbsorbableByPseudorandomness E s (N i) R ∅ ρε.1 ρε.2 γ κ ξ) →
    ((nearFullVerts E s ρε.2).card : ℝ) ≤ n / 100 →
  ∃ N' : Fin k → Finset ι, IsMatchingSystem E s N' ∧
    (∀ i, N i ⊆ N' i ∧ ∀ j ∈ N' i \ N i, E j ∈ R) ∧
    PerfectCoverage E N' (nearFullVerts E s ρε.2)

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 7.7** (absorption when $U$ is large). With the paper's
hierarchy $0 < 1/n_0 \ll \xi \ll \kappa \ll \gamma \ll \rho, \varepsilon \ll 1$, that is, for all
sufficiently small $\rho, \varepsilon > 0$ (jointly), then every sufficiently small $\gamma > 0$,
then every sufficiently small $\kappa > 0$, then every sufficiently small $\xi > 0$, and then every
sufficiently large $n$, the following holds. Let $H$ be a linear multi-hypergraph $H = (E_i)_{i \in
s}$ on a finite vertex set $V$ (a family of subsets of $V$ indexed by a finite set $s$ with $|E_i
\cap E_j| \le 1$ for distinct $i, j \in s$) with $|V| = n$, let $R \subseteq G$, let $S \subseteq U$
with $|S| \ge \gamma n$ if $|U| > (1 - 2\varepsilon) n$, let $k \le \kappa n$ be a natural number,
and let $N_1, \dots, N_k$ be edge-disjoint matchings in $H$ such that for each $i$, $(H, N_i, R, S)$
is absorbable by pseudorandomness (Definition 7.5, (AB3)(i)): for some $\mathcal V$ the common part
below holds and $\bigl| |X \setminus V(N_i)| - \gamma |X| \bigr| \le \kappa n$ for every $X \in
\mathcal F(R)$ and for $X = U$ and $X = S$, where $\mathcal F(R) = \{N_R(u) \cap U : u \in U\} \cup
\{N_R(u) \setminus U : u \in U\}$. If $|U| \ge n/100$, then there are edge-disjoint matchings $N'_1,
\dots, N'_k$ in $H$ with $N_i \subseteq N'_i$ and every edge of $N'_i \setminus N_i$ in $R$, having
perfect coverage of $U$ if $|U| \le (1 - 2\varepsilon) n$ and nearly-perfect coverage of $U$ with
defects in $S$ if $|U| > (1 - 2\varepsilon) n$.

Here $G = H^{(2)}$ is the graph of the two-vertex edges of $H$, $U = \{v \in V : d_G(v) \ge (1 -
\varepsilon) n\}$, and $G'$ is the set of edges of $G$ that meet $U$. A matching is a set of indices
whose edges are pairwise disjoint, $V(N)$ is the union of the edges of $N$, and matchings are
edge-disjoint when their index sets are pairwise disjoint. For a matching $N$ and a set $S$, the
tuple $(H, N, R, S)$ satisfies the common part of absorbability (Definition 7.5) for a family
$\mathcal V$ if $S \subseteq U$, $R \subseteq G$, $U, V \in \mathcal V$, $R$ is a $(\rho, 10\gamma,
\xi, \varepsilon)$-absorber for $\mathcal V$, and no edge of $N$ lies in $R$. A set $R$ of
two-element sets is a $(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of
vertex sets (Definition 7.2) if $R \subseteq G'$; for every $X \in \mathcal V$ and every vertex $v$,
$\bigl| |N_R(v) \cap X| - \rho |N_{G'}(v) \cap X| \bigr| \le \gamma n$ and $\bigl| |N_R(v) \setminus
X| - \rho |N_{G'}(v) \setminus X| \bigr| \le \gamma n$, where $N_R(v) = \{u : \{u, v\} \in R\}$; and
for all disjoint $S, T \subseteq V$ with $|S|, |T| \ge \xi n$, $e_{G' \cap R}(S, T) \le \rho \,
e_{G'}(S, T) + \xi |S| |T|$, where $e_F(S, T)$ is the number of pairs $(x, y) \in S \times T$ with
$\{x, y\} \in F$. Matchings $N'_1, \dots, N'_k$ have perfect coverage of $U$ if each covers $U$, and
nearly-perfect coverage of $U$ with defects in $S$ if every vertex of $U$ is missed by at most one
$N'_i$ and each $N'_i$ misses at most one vertex of $U$, which then lies in $S$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 7.7)][kang2023efl]. -/
def Lemma77Statement : Prop :=
  ∀ᶠ ρε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ),
  ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s : Finset ι), IsLinearFam E s →
  ∀ R : Finset (Finset V), R ⊆ twoEdges E s →
  ∀ S : Finset V, S ⊆ nearFullVerts E s ρε.2 →
    ((1 - 2 * ρε.2) * n < (nearFullVerts E s ρε.2).card → γ * n ≤ (S.card : ℝ)) →
  ∀ k : ℕ, (k : ℝ) ≤ κ * n → ∀ N : Fin k → Finset ι, IsMatchingSystem E s N →
    (∀ i, AbsorbableByPseudorandomness E s (N i) R S ρε.1 ρε.2 γ κ ξ) →
    (n : ℝ) / 100 ≤ (nearFullVerts E s ρε.2).card →
  ∃ N' : Fin k → Finset ι, IsMatchingSystem E s N' ∧
    (∀ i, N i ⊆ N' i ∧ ∀ j ∈ N' i \ N i, E j ∈ R) ∧
    (((nearFullVerts E s ρε.2).card : ℝ) ≤ (1 - 2 * ρε.2) * n →
      PerfectCoverage E N' (nearFullVerts E s ρε.2)) ∧
    ((1 - 2 * ρε.2) * n < (nearFullVerts E s ρε.2).card →
      NearlyPerfectCoverage E N' (nearFullVerts E s ρε.2) S)

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Observation 7.8.** Let $\rho \in (0, 1]$. There is $\xi_0 > 0$
such that for every $\xi \in (0, \xi_0)$ the following holds. Let $A, B$ be disjoint subsets of a
finite set and let $G$ be a bipartite graph with parts $A$ and $B$ (every edge is $\{a, b\}$ with $a
\in A$, $b \in B$) that is upper $(\rho, \xi)$-regular on $A \cup B$: $e_G(S, T) \le (\rho +
\xi)|S||T|$ for all disjoint $S, T \subseteq A \cup B$ with $|S|, |T| \ge \xi |A \cup B|$, where
$e_G(S, T)$ is the number of pairs $(x, y) \in S \times T$ with $\{x, y\} \in G$. If $|A \cup B| \le
\rho |A| / \xi$ and every $v \in A$ has $d_G(v) \ge 2 \rho |A|$, then $G$ has a matching (a set of
pairwise disjoint edges) covering $A$. (The paper's hierarchy is $0 < \xi \ll \rho \le 1$.)

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 7.8)][kang2023efl]. -/
def Obs78Statement : Prop :=
  ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
  ∀ (W : Type) [Fintype W] [DecidableEq W] (A B : Finset W) (G : Finset (Finset W)),
    Disjoint A B → (∀ e ∈ G, ∃ a ∈ A, ∃ b ∈ B, e = {a, b}) →
    IsUpperRegGraphOn (A ∪ B) G ρ ξ → ((A ∪ B).card : ℝ) ≤ ρ * A.card / ξ →
    (∀ v ∈ A, 2 * ρ * A.card ≤ (degree G v : ℝ)) →
  ∃ M ⊆ G, (M : Set (Finset W)).PairwiseDisjoint id ∧ A ⊆ M.biUnion id

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Observation 7.9.** Let $\rho \in (0, 1]$. There is $\xi_0 > 0$
such that for every $\xi \in (0, \xi_0)$ there is $m_0$ such that for every even $m \ge m_0$ the
following holds. Let $X$ be a set of $m$ elements of a finite set and let $G$ be a graph on $X$ (a
set of two-element subsets of $X$) that is upper $(\rho, \xi)$-regular on $X$: $e_G(S, T) \le
(\rho + \xi)|S||T|$ for all disjoint $S, T \subseteq X$ with $|S|, |T| \ge \xi m$, where $e_G(S, T)$
is the number of pairs $(x, y) \in S \times T$ with $\{x, y\} \in G$. If every $v \in X$ has $d_G(v)
\ge 3 \rho m / 4$, then $G$ has a perfect matching: a set of pairwise disjoint edges covering $X$.
(The paper's hierarchy is $0 < 1/m \ll \xi \ll \rho \le 1$.)

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 7.9)][kang2023efl]. -/
def Obs79Statement : Prop :=
  ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ m in atTop,
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : Finset W) (G : Finset (Finset W)),
    X.card = m → Even m → (∀ e ∈ G, e.card = 2 ∧ e ⊆ X) → IsUpperRegGraphOn X G ρ ξ →
    (∀ v ∈ X, 3 * ρ * m / 4 ≤ (degree G v : ℝ)) →
  ∃ M ⊆ G, (M : Set (Finset W)).PairwiseDisjoint id ∧ X ⊆ M.biUnion id

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 7.11** (absorption for small matchings and huge edges).
With the paper's hierarchy $0 < 1/n_0 \ll \xi \ll \gamma \ll \rho, \varepsilon \ll 1$, that is, for
all sufficiently small $\rho, \varepsilon > 0$ (jointly), then every sufficiently small $\gamma >
0$, then every sufficiently small $\xi > 0$, and then every sufficiently large $n$, the following
holds. Let $H$ be a linear hypergraph on a finite vertex set $V$ with $|V| = n$, let $R \subseteq
G$, let $S \subseteq U$ with $|S| > (\gamma + \varepsilon) n$ if $|U| > (1 - 10\varepsilon) n$, let
$k \le \gamma n$ be a natural number, and let $N_1, \dots, N_k$ be pairwise disjoint matchings in
$H$ such that for each $i$ either $(H, N_i, R, S)$ is absorbable by smallness (Definition 7.5,
(AB3)(ii): for some $\mathcal V$ the common part below holds and $|V(N_i)| \le \gamma n$), or it is
absorbable by typicality (Definition 7.5, (AB3)(iii): for some $\mathcal V$ the common part below
holds, $|V(N_i) \cap U| \le \varepsilon n$ and $U \cup V(N_i), U \setminus V(N_i) \in \mathcal V$)
and $N_i$ is not difficult (Definition 7.10: $N_i$ is difficult if $|V \setminus U| \ge 2$ and $4
|(V \setminus U) \cap V(N_i)| \ge 3 |V \setminus U|$). Then there are pairwise disjoint matchings
$N'_1, \dots, N'_k$ in $H$ with $N_i \subseteq N'_i \subseteq N_i \cup R$, having perfect coverage
of $U$ if $|U| \le (1 - 10\varepsilon) n$ and nearly-perfect coverage of $U$ with defects in $S$ if
$|U| > (1 - 10\varepsilon) n$.

Here $G = H^{(2)}$ is the graph of the two-vertex edges of $H$, $U = \{v \in V : d_G(v) \ge (1 -
\varepsilon) n\}$, and $G'$ is the set of edges of $G$ that meet $U$; a matching is a set of
pairwise disjoint edges and $V(N)$ is the union of the edges of $N$. For a matching $N$ and a set
$S$, the tuple $(H, N, R, S)$ satisfies the common part of absorbability (Definition 7.5) for a
family $\mathcal V$ if $S \subseteq U$, $R \subseteq G$, $U, V \in \mathcal V$, $R$ is a $(\rho,
10\gamma, \xi, \varepsilon)$-absorber for $\mathcal V$, and no edge of $N$ lies in $R$. A set $R$ of
two-element sets is a $(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of
vertex sets (Definition 7.2) if $R \subseteq G'$; for every $X \in \mathcal V$ and every vertex $v$,
$\bigl| |N_R(v) \cap X| - \rho |N_{G'}(v) \cap X| \bigr| \le \gamma n$ and $\bigl| |N_R(v) \setminus
X| - \rho |N_{G'}(v) \setminus X| \bigr| \le \gamma n$, where $N_R(v) = \{u : \{u, v\} \in R\}$; and
for all disjoint $S, T \subseteq V$ with $|S|, |T| \ge \xi n$, $e_{G' \cap R}(S, T) \le \rho \,
e_{G'}(S, T) + \xi |S| |T|$, where $e_F(S, T)$ is the number of pairs $(x, y) \in S \times T$ with
$\{x, y\} \in F$. Matchings $N'_1, \dots, N'_k$ have perfect coverage of $U$ if each covers $U$, and
nearly-perfect coverage of $U$ with defects in $S$ if every vertex of $U$ is missed by at most one
$N'_i$ and each $N'_i$ misses at most one vertex of $U$, which then lies in $S$. The paper's
hierarchy also lists $\kappa$, which these two kinds of absorbability do not involve; it is
omitted.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 7.11)][kang2023efl]. -/
def Lemma711Statement : Prop :=
  ∀ᶠ ρε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ),
  ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H → ∀ R : Finset (Finset V), R ⊆ twoEdges id H →
  ∀ S : Finset V, S ⊆ nearFullVerts id H ρε.2 →
    ((1 - 10 * ρε.2) * n < (nearFullVerts id H ρε.2).card →
      (γ + ρε.2) * n < (S.card : ℝ)) →
  ∀ k : ℕ, (k : ℝ) ≤ γ * n → ∀ N : Fin k → Finset (Finset V), IsMatchingSystem id H N →
    (∀ i, AbsorbableBySmallness id H (N i) R S ρε.1 ρε.2 γ ξ ∨
      (AbsorbableByTypicality id H (N i) R S ρε.1 ρε.2 γ ξ ∧ ¬ IsDifficult id H ρε.2 (N i))) →
  ∃ N' : Fin k → Finset (Finset V), IsMatchingSystem id H N' ∧
    (∀ i, N i ⊆ N' i ∧ N' i \ N i ⊆ R) ∧
    (((nearFullVerts id H ρε.2).card : ℝ) ≤ (1 - 10 * ρε.2) * n →
      PerfectCoverage id N' (nearFullVerts id H ρε.2)) ∧
    ((1 - 10 * ρε.2) * n < (nearFullVerts id H ρε.2).card →
      NearlyPerfectCoverage id N' (nearFullVerts id H ρε.2) S)

/-- **A huge edge extends to a large matching, or $\chi'(H) \le n$**
(Kang–Kelly–Kühn–Methuku–Osthus, Lemma 7.12). There is $\beta_0 > 0$ such that for every $\beta \in
(0, \beta_0)$ there is $n_0$ with the following property for every $n \ge n_0$. Let $H$ be a linear
hypergraph on a finite vertex set $V$ with $|V| = n$ in which every edge has at least two vertices,
and let $e \in H$ be huge: $|e| \ge \beta n / 4$. For $d \in \mathbb N$ let $V^{(d)}(H)$ be the set
of vertices of degree exactly $d$ in $H$. Then (7.12:a) there is a matching $M' \subseteq H$
(pairwise disjoint edges) with $e \in M'$, all of whose other edges have exactly two vertices, that
covers every vertex of $V^{(n-1)}(H)$ and all except at most five vertices of $V^{(n-2)}(H)$; or
(7.12:b) $H$ admits a proper edge colouring with colours in $[n] = \{0, \dots, n-1\}$. The paper
also assumes that $\{e\}$ is a difficult matching; its proof does not use this, and the hypothesis
is dropped, so this form is stronger.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 7.12)][kang2023efl]. -/
def Lemma712Statement : Prop :=
  ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V],
  Fintype.card V = n → ∀ H : Finset (Finset V), IsLinear H → (∀ f ∈ H, 2 ≤ f.card) →
  ∀ e ∈ H, β * n / 4 ≤ (e.card : ℝ) →
    (∃ M ⊆ H, e ∈ M ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ f ∈ M, f ≠ e → f.card = 2) ∧ degEq H (n - 1) ⊆ M.biUnion id ∧
        (degEq H (n - 2) \ M.biUnion id).card ≤ 5) ∨
      EdgeColorable H n

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
