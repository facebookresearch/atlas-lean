/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family

/-!
# Statements for optimal edge colourings of graphs (Section 9)

`Prop`-valued statements of the results of Section 9 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698), numbered as in arXiv v2. Graphs are sets of two-element
vertex sets; $\Delta(G)$ and $\delta(G)$ are expressed through an explicit integer $\Delta$
that is attained, resp. a vertex of minimum degree.

## Main definitions

* `Obs91Statement`, `Lemma92Statement`, `Obs94Statement`, `Thm95Statement`
  (Glock–Kühn–Osthus), `Cor96Statement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Observation 9.1.** Let $A, B$ be disjoint subsets of a finite
set and let $G$ be a bipartite graph with parts $A$ and $B$ (every edge is $\{a, b\}$ with $a \in
A$, $b \in B$). Let $\delta_A, \delta_B \in \mathbb N$ with $d_G(a) \ge \delta_A$ for every $a \in
A$ and $d_G(b) \ge \delta_B$ for every $b \in B$. If $|A| \le |B|$ and $\delta_A + \delta_B \ge
|A|$, then $G$ has a matching (a set of pairwise disjoint edges) covering $A$. The paper takes
$\delta_A$ and $\delta_B$ to be the least degrees in $A$ and in $B$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 9.1)][kang2023efl]. -/
def Obs91Statement : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (A B : Finset W) (G : Finset (Finset W)),
    Disjoint A B → (∀ e ∈ G, ∃ a ∈ A, ∃ b ∈ B, e = {a, b}) →
  ∀ dA dB : ℕ, (∀ a ∈ A, dA ≤ degree G a) → (∀ b ∈ B, dB ≤ degree G b) →
    A.card ≤ B.card → A.card ≤ dA + dB →
  ∃ M ⊆ G, (M : Set (Finset W)).PairwiseDisjoint id ∧ A ⊆ M.biUnion id

/-- **Edge colourings avoiding forbidden colours** (Kang–Kelly–Kühn–Methuku–Osthus, Lemma 9.2). Let
$\delta \in (0, 1)$, let $G$ be a graph on a finite vertex set $V$ (a set of two-element subsets of
$V$) with $n = |V|$, let $C$ be a finite set of colours, taken from a nonempty set, with $|C| \ge 7
\delta n$, and for every vertex $w$ let $C_w \subseteq C$, such that (i) $d_G(w) \le |C| - |C_w|$
for every vertex $w$; (ii) some $U \subseteq V$ with $|U| \le \delta n$ meets every edge of $G$;
(iii) $|C_w| \le \delta n$ for every vertex $w$; and (iv) every $c \in C$ lies in $C_w$ for at most
$\delta n$ vertices $w$. Then $G$ has a proper edge colouring $\varphi$ (distinct edges sharing a
vertex get distinct colours) with $\varphi(e) \in C$ for every edge $e$ and $\varphi(uv) \notin C_u
\cup C_v$ for every edge $uv$. The colours are taken from a nonempty set because a colouring here
assigns a colour to every subset of $V$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 9.2)][kang2023efl]. -/
def Lemma92Statement : Prop :=
  ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Finset (Finset V)),
    (∀ e ∈ G, e.card = 2) →
  ∀ (κ : Type) [DecidableEq κ] [Nonempty κ] (C : Finset κ), 7 * δ * Fintype.card V ≤ (C.card : ℝ) →
  ∀ Cw : V → Finset κ, (∀ w, Cw w ⊆ C) → (∀ w, degree G w + (Cw w).card ≤ C.card) →
    (∃ U : Finset V, (U.card : ℝ) ≤ δ * Fintype.card V ∧ ∀ e ∈ G, (e ∩ U).Nonempty) →
    (∀ w, ((Cw w).card : ℝ) ≤ δ * Fintype.card V) →
    (∀ c ∈ C, ((univ.filter fun w => c ∈ Cw w).card : ℝ) ≤ δ * Fintype.card V) →
  ∃ φ : Finset V → κ, IsProperEdgeColoring G φ ∧ ∀ e ∈ G, φ e ∈ C ∧ ∀ w ∈ e, φ e ∉ Cw w

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Observation 9.4** (robustness of lower regularity). Let
$\alpha, \xi, \rho \in (0, 1)$ and let $V$ be a finite vertex set with $n = |V|$. For sets $F$ of
vertex sets and $S, T \subseteq V$, let $e_F(S, T)$ be the number of pairs
$(x, y) \in S \times T$ with $\{x, y\} \in F$. A set $R$ is lower $(\rho, \xi, G)$-regular if
$e_{G \cap R}(S, T) \ge \rho \, e_G(S, T) - \xi |S| |T|$ for all disjoint $S, T \subseteq V$ with
$|S|, |T| \ge \xi n$; a set $G$ is lower $(\rho, \xi)$-regular on $X \subseteq V$ if
$e_G(S, T) \ge (\rho - \xi) |S| |T|$ for all disjoint $S, T \subseteq X$ with
$|S|, |T| \ge \xi |X|$.

(9.4.1) If $R \subseteq G$ are sets of vertex sets, $R$ is lower $(\rho, \xi, G)$-regular, and
$R' \subseteq R$ is such that every vertex lies in at most $\alpha n$ members of
$R \setminus R'$, then $R'$ is lower $(\rho, \xi + \alpha^{1/2}, G)$-regular.

(9.4.2) If $X \subseteq V$, $H$ is a graph on $V$ (a set of two-element subsets of $V$),
$G \subseteq H$ has all its edges inside $X$ and is lower $(\rho, \xi)$-regular on $X$, and
$n \le (1 + \alpha \xi) |X|$, then $H$ is lower $(\rho (1 - \alpha)^2, \xi / (1 - \alpha))$-regular
on $V$.

In the paper $G$ is a graph throughout; (9.4.1) here allows any sets of vertex sets.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 9.4)][kang2023efl]. -/
def Obs94Statement : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    (∀ G R R' : Finset (Finset V), R ⊆ G → IsLowerReg R G ρ ξ → R' ⊆ R →
      (∀ v, (degree (R \ R') v : ℝ) ≤ α * Fintype.card V) →
      IsLowerReg R' G ρ (ξ + α ^ (1 / 2 : ℝ))) ∧
    (∀ (X : Finset V) (G H : Finset (Finset V)), (∀ e ∈ G, e ⊆ X) → G ⊆ H →
      (∀ e ∈ H, e.card = 2) → IsLowerRegGraphOn X G ρ ξ →
      (Fintype.card V : ℝ) ≤ (1 + α * ξ) * X.card →
      IsLowerRegGraphOn univ H (ρ * (1 - α) ^ 2) (ξ / (1 - α)))

/-- **Glock–Kühn–Osthus theorem** (Kang–Kelly–Kühn–Methuku–Osthus, Theorem 9.5). Let $p \in (0, 1)$.
With the paper's hierarchy $0 < 1/n_0 \ll \nu, \varepsilon \ll p < 1$, that is, for all sufficiently
small $\nu, \varepsilon > 0$ (jointly) and then every sufficiently large $n$, the following holds.
Let $G$ be a graph (a set of two-element subsets) on a finite vertex set $V$ with $|V| = n$ that is
lower $(p, \varepsilon)$-regular: $e_G(S, T) \ge (p - \varepsilon) |S| |T|$ for all disjoint $S, T
\subseteq V$ with $|S|, |T| \ge \varepsilon n$, where $e_G(S, T)$ is the number of pairs $(x, y) \in
S \times T$ with $\{x, y\} \in G$. Let $\Delta = \Delta(G)$ be its maximum degree, assume $\Delta -
d_G(v) \le \nu n$ for every vertex $v$ (that is, $\Delta(G) - \delta(G) \le \nu n$), and let
$\mathrm{def}(v) = \Delta - d_G(v)$. If $n$ is even and some vertex $w$ of minimum degree satisfies
$\mathrm{def}(w) \le \sum_{v \ne w} \mathrm{def}(v)$, then $G$ admits a proper edge colouring with
colours in $[\Delta] = \{0, \dots, \Delta - 1\}$, so $\chi'(G) = \Delta(G)$.

Source: [S. Glock, D. Kühn and D. Osthus, *Optimal path and cycle decompositions of dense
quasirandom graphs* (Theorem 1.6 and the remark below it)][glock2016optimal]. -/
def Thm95Statement : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ νε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) → IsLowerRegGraphOn univ G p νε.2 →
  ∀ Δ : ℕ, (∀ v, degree G v ≤ Δ) → (∃ v, degree G v = Δ) →
    (∀ v, (Δ : ℝ) - degree G v ≤ νε.1 * n) → Even n →
    (∃ w, (∀ v, degree G w ≤ degree G v) ∧
      Δ - degree G w ≤ ∑ v ∈ univ.erase w, (Δ - degree G v)) →
    EdgeColorable G Δ

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Corollary 9.6.** Let $p \in (0, 1)$. With the paper's
hierarchy $0 < 1/n_0 \ll \eta, \varepsilon \ll p < 1$, that is, for all sufficiently small $\eta,
\varepsilon > 0$ (jointly) and then every sufficiently large $n$, the following holds. Let $G$ be a
graph (a set of two-element subsets) on a finite vertex set $V$ with $|V| = n$ that is lower $(p,
\varepsilon)$-regular: $e_G(S, T) \ge (p - \varepsilon) |S| |T|$ for all disjoint $S, T \subseteq V$
with $|S|, |T| \ge \varepsilon n$, where $e_G(S, T)$ is the number of pairs $(x, y) \in S \times T$
with $\{x, y\} \in G$. Let $\Delta = \Delta(G)$ be its maximum degree and assume $\Delta - d_G(v)
\le \eta n$ for every vertex $v$. If at least $\Delta$ vertices have degree less than $\Delta$, then
$G$ admits a proper edge colouring with colours in $[\Delta] = \{0, \dots, \Delta - 1\}$, so
$\chi'(G) = \Delta(G)$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Corollary 9.6)][kang2023efl]. -/
def Cor96Statement : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ ηε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) → IsLowerRegGraphOn univ G p ηε.2 →
  ∀ Δ : ℕ, (∀ v, degree G v ≤ Δ) → (∃ v, degree G v = Δ) →
    (∀ v, (Δ : ℝ) - degree G v ≤ ηε.1 * n) →
    Δ ≤ (univ.filter fun v => degree G v < Δ).card →
    EdgeColorable G Δ

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
