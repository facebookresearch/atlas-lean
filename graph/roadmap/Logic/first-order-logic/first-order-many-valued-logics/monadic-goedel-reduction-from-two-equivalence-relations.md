# Validity in the theory of two equivalence relations reduces to monadic Gödel validity

Let $V \subseteq [0, 1]$ be an infinite closed Gödel set (containing $0$ and $1$ and closed under infima and suprema in $[0, 1]$, equivalently an infinite topologically closed subalgebra of the standard [Gödel chain](goedel-chains.md) $[0, 1]_{\mathrm{G}}$, hence a [complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md) under the usual order on $[0, 1]$), and suppose there exists $p \in V$ with $p < 1$ such that the set $V_p = \{y \in V : y \leq p\}$ is infinite. Let $\mathcal{L}$ be a monadic first-order language (unary predicate symbols only, no constant or function symbols) containing the two distinct unary predicate symbols $P_1$ and $P_2$. Then validity in the [classical first-order theory of two equivalence relations](classical-theory-of-two-equivalence-relations.md) $\mathbf{CE}$ (on prenex conjunctive normal form formulas) reduces to monadic Gödel validity $\mathrm{monTAUT}_{V}\forall$ via the [monadic Gödel translation](monadic-goedel-translation-of-two-equivalence-relations.md) $S \mapsto S^\sharp$: for every prenex conjunctive normal form formula $S$ of $\mathbf{CE}$,

$$
S \text{ is valid in } \mathbf{CE} \quad \text{if and only if} \quad S^\sharp \in \mathrm{monTAUT}_{V}\forall,
$$

where $S^\sharp \in \mathrm{monTAUT}_{V}\forall$ means that $\|S^\sharp\|^{V}_{\mathbf{M}, v} = 1$ for every $V$-model $\mathbf{M}$ for $\mathcal{L}$ and every evaluation $v$ of the variables in the domain of $\mathbf{M}$.

## Remarks

The source's claims beyond the statement above. Baaz, Ciabattoni and Fermüller prove this equivalence as the main step in the proof of their Theorem 2 (Section 4, pp. 7–9), reducing a countermodel of $S$ in $\mathbf{CE}$ to a countable domain by the Löwenheim–Skolem theorem and mapping equivalence classes injectively into $V_p$, and conversely extracting two equivalence relations on the domain of a $V$-countermodel of $S^\sharp$ via equality of predicate values. On p. 7 the source prints $\mathbf{G}_\uparrow$ where $\mathbf{G}_V$ is meant when naming the induced interpretation $\mathcal{I}(\mathcal{M})$.

## Depends on

- [Classical first-order theory of two equivalence relations](classical-theory-of-two-equivalence-relations.md)
- [Gödel chains](goedel-chains.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md)
- [Translation of two equivalence relations into monadic Gödel logic](monadic-goedel-translation-of-two-equivalence-relations.md)

## Proof depends on

- [Downward Löwenheim–Skolem theorem](../../model-theory/downward-lowenheim-skolem-theorem.md)

## Sources

- M. Baaz, A. Ciabattoni and C. G. Fermüller, "Monadic Fragments of Gödel Logics: Decidability and Undecidability Results", in *Logic for Programming, Artificial Intelligence, and Reasoning (LPAR 2007)*, Lecture Notes in Computer Science 4790, Springer, 2007, pp. 77–91, doi:10.1007/978-3-540-75560-9_8 (not read; unverified); read in the authors' 15-page copy at <https://www.logic.at/staff/agata/lpar07.pdf>, whose page numbers are cited: Section 2, pp. 2–4 (semantics of first-order Gödel logics), and Section 4, proof of Theorem 2, pp. 7–9.
