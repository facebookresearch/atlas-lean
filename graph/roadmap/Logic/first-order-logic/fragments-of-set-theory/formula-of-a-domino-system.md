# The formula of a domino system

Let $\mathbb D = (D, H, V)$ be a domino system: a finite nonempty set $D = \{d_1, \ldots, d_\ell\}$ of distinct domino types and maps $H, V$ assigning to each $d \in D$ subsets $H(d), V(d) \subseteq D$, that is, the [quadrant tiling instance](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) $(D, \{(d, d') : d' \in H(d)\}, \{(d, d') : d' \in V(d)\})$ with $D \neq \emptyset$. Let $N$ and $Z$ be distinct set variables and $S, Q_1, \ldots, Q_\ell$ pairwise distinct map variables. For a [pairing function](pairing-function.md) $\pi$ and sets $f$ and $g$ of $\pi$-pairs, write

$$
f^{-1} = \{\pi(v, u) : \pi(u, v) \in f\}, \qquad f \circ g = \{\pi(u, w) : \pi(u, v) \in f \text{ and } \pi(v, w) \in g \text{ for some } v\},
$$

so that $f \circ g$ takes first $f$ and then $g$. The *formula of $\mathbb D$* is the source's

$$
\varphi_{\mathbb D} = \mathtt{is\_Peano}(N, Z, S) \wedge \mathrm{partition}(Q_1, \ldots, Q_\ell; N \times N) \wedge \bigwedge_{i=1}^{\ell} \mathrm{hor}_i \wedge \bigwedge_{i=1}^{\ell} \mathrm{ver}_i,
$$

read by its meaning: a [pair-aware interpretation](pair-aware-interpretation.md) $I = (M^I, \pi^I)$ *satisfies* $\varphi_{\mathbb D}$ if, with $\pi = \pi^I$ above,

1. $I$ satisfies the [Peano-system formula](peano-system-formula.md) $\mathtt{is\_Peano}(N, Z, S)$;
2. ($\mathrm{partition}$) $I N \times_{\pi^I} I N \subseteq I Q_1 \cup \cdots \cup I Q_\ell$, and $I Q_i \cap I Q_j = \emptyset$ for all $i \neq j$;
3. ($\mathrm{hor}_i$) $(I S)^{-1} \circ I Q_i \subseteq \bigcup_{j : d_j \in H(d_i)} I Q_j$ for $i = 1, \ldots, \ell$;
4. ($\mathrm{ver}_i$) $I Q_i \circ I S \subseteq \bigcup_{j : d_j \in V(d_i)} I Q_j$ for $i = 1, \ldots, \ell$.

Here $I N \times_{\pi^I} I N = \{\pi^I(u, v) : u, v \in I N\}$, and an empty union is $\emptyset$. The formula $\varphi_{\mathbb D}$ is *satisfiable* if some pair-aware interpretation satisfies it.

## Remarks

The source's claims beyond the statement above. The source defines $\varphi_{\mathbb D}$ in the proof of Theorem 2 (p. 234) through abbreviations that use map constructs of its Table 1: $\mathrm{partition}(\mathsf Q_1, \ldots, \mathsf Q_\ell; \mathsf N \times \mathsf N) = \mathsf N \times \mathsf N \subseteq \mathsf Q_1 \cup \ldots \cup \mathsf Q_\ell \wedge \bigwedge_{i \neq j} (\mathsf Q_i \cap \mathsf Q_j = \emptyset)$, $\mathrm{hor}_i = S^{-1} \circ \mathsf Q_i \subseteq \bigcup_{d_j \in H(d_i)} \mathsf Q_j$ and $\mathrm{ver}_i = \mathsf Q_i \circ S \subseteq \bigcup_{d_j \in V(d_i)} \mathsf Q_j$. The page writes the abbreviations by their meaning: $\mathsf N \times \mathsf N$, $\cup$ and $\cap$ by the Table 1 rows for $f = x \times y$, $f = g \cup h$ and $f = g \cap h$ (p. 226), $\mathsf S^{-1}$ by the row for $f = g^{-1}$, $(\forall [x, y] \in f)([y, x] \in g) \wedge (\forall [x, y] \in g)([y, x] \in f)$, and $\circ$ by the row for $f \circ g \subseteq h$, $(\forall [x, y] \in f)(\forall [x', y'] \in g)(y = x' \to [x, y'] \in h)$ (p. 226), which fixes the order: first $f$, then $g$. The source's statement that $\varphi_{\mathbb D}$ can be written as a formula of $\forall^{\pi+2\mathrm{dom}}_{0,2}$ is on the page [The formula of a domino system expands into a formula with two domain literals](formula-of-a-domino-system-expands-to-two-domain-literals.md).

## Depends on

- [The quadrant tiling problem](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [The Peano-system formula](peano-system-formula.md)
- [Pairing functions on the von Neumann universe](pairing-function.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: proof of Theorem 2, p. 234; Table 1, p. 226; Definition 1, p. 233.
