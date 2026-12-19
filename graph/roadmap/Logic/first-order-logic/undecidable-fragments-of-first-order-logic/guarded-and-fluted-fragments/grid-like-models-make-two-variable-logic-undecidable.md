# Grid-like models make two-variable logic undecidable

If a two-variable sentence holds in expansions of the infinite grid and of a finite torus whose side is a multiple of each prescribed positive integer from a class of structures, and every model of it from the class is grid-like, then satisfiability and finite satisfiability of two-variable logic over the class are undecidable.

Let $G_{\mathbb Z} = (\mathbb Z^2, H, V)$ be the grid on $\mathbb Z \times \mathbb Z$, with $H = \{((p, q), (p + 1, q))\}$ and $V = \{((p, q), (p, q + 1))\}$, let $G_{\mathbb N}$ be the grid on $\mathbb N \times \mathbb N$, and let $G_m$ be the grid on the finite $m \times m$ torus $\mathbb Z/m\mathbb Z \times \mathbb Z/m\mathbb Z$, for $m \ge 1$, with $H$ and $V$ taken modulo $m$. A structure $\mathfrak G = (G, H, V)$ with two binary relations is *grid-like* if it is infinite and $G_{\mathbb N}$ is homomorphically embeddable into it, or finite and some $G_m$ is homomorphically embeddable into it; a homomorphism maps $H$-pairs to $H$-pairs and $V$-pairs to $V$-pairs; it need not be injective.

**Lemma (Kieroński).** Let $\mathcal C$ be a class of structures with binary symbols $H$ and $V$. As in the tiling reduction, allow finitely many fresh unary symbols with arbitrary interpretations, and require the reduct to the original symbols to lie in $\mathcal C$. Suppose there is a [two-variable](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md) sentence $\eta$ such that

1. $G_{\mathbb Z}$ can be expanded to a structure in $\mathcal C$ satisfying $\eta$,
2. for every positive integer $n$ there is a positive integer $k$ such that $G_{kn}$ can be expanded to a structure in $\mathcal C$ satisfying $\eta$, and
3. every model of $\eta$ from $\mathcal C$ is grid-like.

Then both satisfiability and finite satisfiability of $\mathrm{FO}^2$ over $\mathcal C$ are undecidable. If at least the first and third conditions hold, satisfiability over $\mathcal C$ is undecidable.

## Depends on

- [Two-variable logic and its counting extension](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)

## Expansion

The reduction adds a unary predicate for each tile and enforces exactly one tile at every vertex and compatible labels along $H$ and $V$. A grid homomorphism pulls these labels back. For general satisfiability a finite torus tiling also lifts to the infinite grid. For finite satisfiability a tiling of a torus of side $n$ lifts to the torus of side $kn$ supplied by condition (2); merely having arbitrarily large sizes does not guarantee this divisibility. The second condition and finite satisfiability need the undecidability of tiling some finite torus (periodic tilings), which has no page yet; a good expansion links a page for it. Kieroński presents the lemma without proof, referring to Otto’s earlier grid reduction, and adds that $\mathrm{FO}^2$ is then even a conservative reduction class over $\mathcal C$.

## Sources

- E. Kieroński, "Decidability issues for two-variable logics with several linear orders", in *Computer Science Logic (CSL 2011)*, Leibniz International Proceedings in Informatics 12, Schloss Dagstuhl, 2011, pp. 337–351, doi:[10.4230/LIPIcs.CSL.2011.337](https://doi.org/10.4230/LIPIcs.CSL.2011.337): Section 2.1, the grids, Definition 1 (grid-like structures) and Lemma 3.

- M. Otto, [*Two variable first-order logic over ordered domains*](https://doi.org/10.2307/2695037), *Journal of Symbolic Logic* 66(2), 2001, pp. 685–702. Kieroński’s reference [19] for the earlier tiling technique.
