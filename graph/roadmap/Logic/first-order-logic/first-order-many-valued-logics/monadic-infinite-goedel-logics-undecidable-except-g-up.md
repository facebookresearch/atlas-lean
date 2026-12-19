# Monadic validity is undecidable for every infinite closed Gödel set not order-isomorphic to G↑

Let $V \subseteq [0, 1]$ be an infinite closed Gödel set (an infinite topologically closed subset of $[0, 1]$ containing $0$ and $1$, equivalently an infinite complete subalgebra of the standard [Gödel chain](goedel-chains.md) $[0, 1]_{\mathrm{G}}$, hence a [complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md) under the usual order on $[0, 1]$), and suppose $(V, \leq)$ is not order-isomorphic to $(G_\uparrow, \leq)$, where $G_\uparrow = \{1 - 1/n : n \geq 1\} \cup \{1\}$. Let $\mathcal{L}$ be a countable monadic first-order language (unary predicate symbols only, no constant or function symbols) containing at least two distinct unary predicate symbols. Fix a coding of the formulas of $\mathcal{L}$ by natural numbers that is computable in both directions (encoding a formula is computable, and from a natural number one can decide whether it codes an $\mathcal{L}$-formula and decode it). Then the set of codes of formulas in $\mathrm{monTAUT}_{V}\forall$ (the $\mathcal{L}$-formulas taking value $1$ in every $V$-model under every variable evaluation) is not [decidable by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that $\mathcal{L}$ has at least two distinct unary predicate symbols and fixes a coding computable in both directions.

## Remarks

The source's claims beyond the statement above. Baaz, Ciabattoni and Fermüller state Corollary 1 (Section 4, p. 9) for all infinite-valued monadic Gödel logics $\mathbf{G}_V$ with the possible exception of $\mathbf{G}_\uparrow$, where $\mathbf{G}_\uparrow$ is defined as the logic of $G_\uparrow$ or any closed Gödel set order-isomorphic to it (Section 2, p. 4). The page states the exclusion directly on the order type of the infinite closed Gödel set $V$, and adds the assumptions of at least two unary predicate symbols and a computable coding as on [Monadic Gödel logic is undecidable whenever infinitely many truth values lie below a value strictly less than 1](monadic-goedel-undecidable-below-one.md). Bianchi cites this result as Theorem 20 for infinite complete subalgebras of $[0, 1]_{\mathrm{G}}$ with the possible exception of $G_\uparrow$ (arXiv:1103.6025v2, Section 3.1.1, p. 20), which excludes precisely the infinite closed Gödel sets order-isomorphic to $G_\uparrow$.

## Depends on

- [Gödel chains](goedel-chains.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Monadic Gödel logic is undecidable whenever infinitely many truth values lie below a value strictly less than 1](monadic-goedel-undecidable-below-one.md)
- [An infinite Gödel set with finitely many elements below each non-top value is order-isomorphic to G↑](infinite-goedel-set-without-infinite-initial-segment-is-g-up.md)

## Sources

- M. Baaz, A. Ciabattoni and C. G. Fermüller, "Monadic Fragments of Gödel Logics: Decidability and Undecidability Results", in *Logic for Programming, Artificial Intelligence, and Reasoning (LPAR 2007)*, Lecture Notes in Computer Science 4790, Springer, 2007, pp. 77–91, doi:10.1007/978-3-540-75560-9_8 (not read; unverified); read in the authors' 15-page copy at <https://www.logic.at/staff/agata/lpar07.pdf>, whose page numbers are cited: Section 2, p. 4, and Section 4, Corollary 1 with proof, p. 9.
- M. Bianchi, "First-order nilpotent minimum logics: first steps", *Archive for Mathematical Logic* 52(3–4):295–316, 2013, doi:10.1007/s00153-012-0317-4 (not read; unverified); read as arXiv:1103.6025v2, <https://arxiv.org/abs/1103.6025v2>, whose page numbers are cited: Section 3.1.1, Theorem 20, p. 20.
