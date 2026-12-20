# Emptiness of a subshift of finite type reduces to the domino game

For every $d > 0$, a computable transformation of subshift-of-finite-type presentations turns the question whether a
subshift of finite type on $\mathbb{Z}^d$ is empty into the question whether the first player wins a two-player domino
game on $\mathbb{Z}^d$.

**Proposition.** Let $d > 0$. There is a computable map sending each SFT presentation $(\mathcal{A}, \mathcal{F})$ on
$\mathbb{Z}^d$ to an SFT presentation $(\mathcal{A}', \mathcal{F}')$ on $\mathbb{Z}^d$ such that $X_{\mathcal{F}} = \emptyset$ if and only if
$A$ has a winning strategy in the [domino game](the-two-player-domino-game.md) $\Gamma(\mathcal{A}', \mathcal{F}', \mathbb{Z}^d)$. In
other words, the
[domino problem](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/domino-problem-of-a-group.md)
$\mathrm{DP}(\mathbb{Z}^d)$ of $\mathbb{Z}^d$ with its standard generators, the set of presentations of empty subshifts of finite
type (which the source calls $\mathrm{codomino}(\mathbb{Z}^d)$),
[many-one reduces](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to the
domino game problem $\mathrm{dgame}(\mathbb{Z}^d)$.

## Depends on

- [The two-player domino game](the-two-player-domino-game.md)
- [Domino problem of a finitely generated group](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/domino-problem-of-a-group.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)
- [Finite topological spaces are compact](../../../../Topology/compactness/finite-topological-space-compact.md)

## Proof

Assume that every pattern of $\mathcal{F}$ has support $\Lambda_n = \{-n, \dots, n\}^d$, let $\blacksquare \notin \mathcal{A}$ be a fresh
symbol, put $\mathcal{A}' = (\mathcal{A} \times \mathcal{A} \times \{\leftarrow, \rightarrow\}) \cup \{\blacksquare\}$ and $e_1 = (1, 0, \dots, 0)$. In
a pattern over $\mathcal{A}'$, a cell $i$ is *interpreted* by each of the following letters of $\mathcal{A}$: the first
component of the letter at $i$; the second component of the letter at $i - e_1$ if its arrow is $\rightarrow$; and the
second component of the letter at $i + e_1$ if its arrow is $\leftarrow$ (the symbol $\blacksquare$ and uncoloured cells
give nothing). Let $\mathcal{F}'$ be the set of patterns over $\mathcal{A}'$ on $\Lambda_{n+1}$ whose every interpretation on
$\Lambda_n$ lies in $\mathcal{F}$; in particular a pattern in which a cell of $\Lambda_n$ has no interpretation lies in $\mathcal{F}'$.

If $X_{\mathcal{F}} = \emptyset$, compactness of $\mathcal{A}^{\mathbb{Z}^d}$ gives an $m$ such that every pattern on $\Lambda_m$
contains a pattern of $\mathcal{F}$. Player $A$ places $\blacksquare$ on a free cell closest to $0$; $B$ must answer next to it
and give it an interpretation, or $A$ soon surrounds a cell with no interpretation. Keeping every cell at most once
interpreted, $A$ eventually forces a pattern on $\Lambda_{m+1}$ with a unique interpretation; that interpretation contains a
pattern of $\mathcal{F}$, so the corresponding pattern over $\mathcal{A}'$ lies in $\mathcal{F}'$. If $x \in X_{\mathcal{F}}$, then $B$ keeps every maximal run of uncoloured cells
along a line of direction $e_1$ infinite or of even length: when $A$ colours $i$ and leaves an odd run to its right, $B$
plays $(x_{i+e_1}, x_i, \leftarrow)$ at $i + e_1$, and symmetrically to the left. Every coloured cell $i$ then admits the
interpretation $x_i$, so every pattern has an interpretation avoiding $\mathcal{F}$ and no pattern of $\mathcal{F}'$ appears.

## Sources

- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: Proposition 2, its proof and Figure 1 in Section 3.2 (Hardness), with the numbering of that version.
