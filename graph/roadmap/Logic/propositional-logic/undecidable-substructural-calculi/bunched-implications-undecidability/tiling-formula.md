# The tiling formula of a finite set of Wang tiles

To every nonempty finite set of Wang tiles is assigned a formula built with meet, join, negation and the two divisions: letters record the four edge colours of a tile and the parities of two grid coordinates.

Let $\mathcal W$ be a nonempty finite set of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), each a $4$-tuple $t = (t_1, t_2, t_3, t_4) \in \mathbb N^4$ whose entries are the colours of its up, down, left and right edges, written $U(t) = t_1$, $D(t) = t_2$, $L(t) = t_3$ and $R(t) = t_4$. Let $C \subseteq \mathbb N$ be the finite nonempty set of colours of the tiles of $\mathcal W$. The formulas are those of the language $\{\wedge, \vee, \neg, \backslash, /\}$ of [disjointive associative models](satisfaction-in-disjointive-associative-models.md) over the propositional letters $p_0, p_1, p_2, \dots$; $\neg$ binds most tightly, then $\backslash$ and $/$, then $\wedge$ and $\vee$.

**Letters.** $\mathsf x = p_0$, $\mathsf y = p_1$, $\mathsf c = p_2$, $\mathsf{ee} = p_3$, $\mathsf{oe} = p_4$, $\mathsf{oo} = p_5$, $\mathsf{eo} = p_6$, $p = p_7$, and, for each colour $j \in C$, $u_j = p_{8 + 4j}$, $d_j = p_{9 + 4j}$, $l_j = p_{10 + 4j}$ and $r_j = p_{11 + 4j}$.

**Conventions.** A finite conjunction or disjunction is taken in increasing order of its index (colours in the order of $\mathbb N$, tiles in the lexicographic order of $\mathbb N^4$) and bracketed to the right; a conjunction over an empty index set is left out, and a disjunction over an empty index set is $p \wedge \neg p$.

**Tiles.** For $t \in \mathcal W$, the *tile formula* is

$$
\theta_t = \Big(u_{t_1} \wedge \bigwedge_{j \in C,\, j \ne t_1} \neg u_j\Big) \wedge \Big(d_{t_2} \wedge \bigwedge_{j \in C,\, j \ne t_2} \neg d_j\Big) \wedge \Big(l_{t_3} \wedge \bigwedge_{j \in C,\, j \ne t_3} \neg l_j\Big) \wedge \Big(r_{t_4} \wedge \bigwedge_{j \in C,\, j \ne t_4} \neg r_j\Big),
$$

and the formulas of the tiles that match $t$ on its right and on its upper edge are

$$
\rho_t = \bigvee_{t' \in \mathcal W,\ R(t) = L(t')} \theta_{t'}, \qquad \upsilon_t = \bigvee_{t'' \in \mathcal W,\ U(t) = D(t'')} \theta_{t''}.
$$

**Abbreviations.**

$$
\mathsf x' = \mathsf x \wedge \mathsf c \wedge \mathsf c \backslash \mathsf c, \qquad \mathsf y' = \mathsf y \wedge \mathsf c \wedge \mathsf c \backslash \mathsf c,
$$

$$
\mathsf{ee}^c = \mathsf{oe} \vee \mathsf{oo} \vee \mathsf{eo}, \qquad \mathsf{oe}^c = \mathsf{ee} \vee \mathsf{oo} \vee \mathsf{eo}, \qquad \mathsf{oo}^c = \mathsf{ee} \vee \mathsf{oe} \vee \mathsf{eo}, \qquad \mathsf{eo}^c = \mathsf{ee} \vee \mathsf{oe} \vee \mathsf{oo},
$$

$$
\alpha_{\mathsf{ee}} = \mathsf{ee} \wedge \neg\mathsf{oe} \wedge \neg\mathsf{oo} \wedge \neg\mathsf{eo} \wedge \neg(\mathsf x' \backslash \mathsf{oe}^c) \wedge \bigvee_{t \in \mathcal W} \Big(\theta_t \wedge \mathsf x \backslash \big[\mathsf{ee} \vee (\mathsf{oe} \wedge \rho_t)\big] \wedge \big[\mathsf{ee} \vee (\mathsf{eo} \wedge \upsilon_t)\big] / \mathsf y\Big),
$$

$$
\alpha_{\mathsf{oe}} = \mathsf{oe} \wedge \neg\mathsf{oo} \wedge \neg\mathsf{eo} \wedge \neg\mathsf{ee} \wedge \neg(\mathsf{oo}^c / \mathsf y') \wedge \bigvee_{t \in \mathcal W} \Big(\theta_t \wedge \mathsf x \backslash \big[\mathsf{oe} \vee (\mathsf{ee} \wedge \rho_t)\big] \wedge \big[\mathsf{oe} \vee (\mathsf{oo} \wedge \upsilon_t)\big] / \mathsf y\Big),
$$

$$
\alpha_{\mathsf{oo}} = \mathsf{oo} \wedge \neg\mathsf{eo} \wedge \neg\mathsf{ee} \wedge \neg\mathsf{oe} \wedge \neg(\mathsf x' \backslash \mathsf{eo}^c) \wedge \bigvee_{t \in \mathcal W} \Big(\theta_t \wedge \mathsf x \backslash \big[\mathsf{oo} \vee (\mathsf{eo} \wedge \rho_t)\big] \wedge \big[\mathsf{oo} \vee (\mathsf{oe} \wedge \upsilon_t)\big] / \mathsf y\Big),
$$

$$
\alpha_{\mathsf{eo}} = \mathsf{eo} \wedge \neg\mathsf{ee} \wedge \neg\mathsf{oe} \wedge \neg\mathsf{oo} \wedge \neg(\mathsf{ee}^c / \mathsf y') \wedge \bigvee_{t \in \mathcal W} \Big(\theta_t \wedge \mathsf x \backslash \big[\mathsf{eo} \vee (\mathsf{oo} \wedge \rho_t)\big] \wedge \big[\mathsf{eo} \vee (\mathsf{ee} \wedge \upsilon_t)\big] / \mathsf y\Big),
$$

and $\alpha = \alpha_{\mathsf{ee}} \vee \alpha_{\mathsf{oe}} \vee \alpha_{\mathsf{oo}} \vee \alpha_{\mathsf{eo}}$.

**The tiling formula** of $\mathcal W$ is

$$
\varphi_{\mathcal W} = \big[\neg(\mathsf x' \backslash \mathsf{oe}^c) \wedge \mathsf c \backslash \alpha \wedge (\mathsf c \backslash \alpha) / \mathsf c \wedge \alpha / \mathsf c\big] \backslash p.
$$

The page fixes the letters and the conventions above, which the source leaves open, and reads the source's set of colours $\{1, \dots, k\}$ as the set $C$ of colours of the tiles of $\mathcal W$ and its term $\mathsf c \backslash \alpha / \mathsf c$ as $(\mathsf c \backslash \alpha) / \mathsf c$.

## Remarks

The source defines: "Given a finite set $\mathcal W$ of tiles, let $\{1, \dots, k\}$ be the finite set of colors involved, where $k \in \mathbb Z^+$, and we introduce propositional letters $u_1, \dots, u_k$, $d_1, \dots, d_k$, $l_1, \dots, l_k$, $r_1, \dots, r_k$. For a tile $t = (t_1, t_2, t_3, t_4)$, by abusing notation, we also write $t$ for the following corresponding conjunction of literals" (Definition 20, p. 46:9), introduces the letters $\mathsf x$, $\mathsf y$, $\mathsf c$, $\mathsf{ee}$, $\mathsf{oe}$, $\mathsf{oo}$, $\mathsf{eo}$ and the abbreviations displayed above (pp. 46:9–46:10), and ends: "Finally, for any propositional variable $p$, we let $\alpha := \alpha_{\mathsf{ee}} \vee \alpha_{\mathsf{oe}} \vee \alpha_{\mathsf{oo}} \vee \alpha_{\mathsf{eo}}$ and $\phi_{\mathcal W} := [\neg(\mathsf x' \backslash \mathsf{oe}^c) \wedge \mathsf c \backslash \alpha \wedge \mathsf c \backslash \alpha / \mathsf c \wedge \alpha / \mathsf c] \backslash p$." (display (2), p. 46:10). Its conventions are "We use the convention that $\neg$ has highest binding power, then $\backslash, /$ and finally $\wedge, \vee$." (p. 46:8) and "$\bot := x \wedge \neg x$ becomes a definable constant" (p. 46:5). The source states: "The tiling formula $\phi_{\mathcal W}$ is designed to ensure a witness to its antecedent in any countermodel; the consequent is inessential." (p. 46:10). The page adds the choice of distinct letters, $p$ included, and the conventions on order, bracketing and empty index sets.

## Depends on

- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Satisfaction and refutation in disjointive associative models](satisfaction-in-disjointive-associative-models.md)

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Definition 6 and the paragraph on $\bot$ (p. 46:5); Section 3, the binding convention (p. 46:8), Definition 20 with display (2) and the paragraph after it (pp. 46:9–46:10).
