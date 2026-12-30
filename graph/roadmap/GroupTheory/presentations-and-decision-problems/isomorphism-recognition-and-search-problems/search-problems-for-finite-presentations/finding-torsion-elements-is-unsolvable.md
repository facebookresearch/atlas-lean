# No algorithm finds a torsion element of a finitely presented group from one of its torsion orders

Write $W(X)$ for the set of words over $X \cup X^{-1}$ and $|g|$ for the [order](../../../orders-and-spectra/element-orders/order-of-an-element.md) of an element $g$ of a group, which is $0$ for an element of infinite order. An element $g$ is a *torsion element* if it has finite order $|g| \ge 2$, and $\mathrm{TorOrd}(G)$ is the set of the orders of the torsion elements of a group $G$.

**Lemma (Chiodo).** No algorithm takes as input a finite presentation $P = \langle X \mid R \rangle$ whose [group](../../../group-basics/group.md) $\overline{P}$ has torsion, together with some $n \in \mathrm{TorOrd}(\overline{P})$, and always returns some $w \in W(X)$ representing a torsion element of $\overline{P}$, whether of order $n$ or of another order.

Here $\overline{P}$ is the [group given by the generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md) of $P$. Fix an effective encoding of the inputs $(P, n)$, where the generators of $P$ are taken from a fixed countable alphabet, its finite relator set $R$ is coded as a list of words and $n$ is a natural number, and of the output words $w \in W(X)$; the sets $X$ and $R$ may be empty. An algorithm for this search problem is a single machine that halts with a correct output on every input $(P, n)$ such that $\overline{P}$ has torsion and $n \in \mathrm{TorOrd}(\overline{P})$; nothing is required of it on other inputs, since the source's algorithms are partial (pp. 1–2; Lemma 3.4, p. 7).

## Depends on

- [Group](../../../group-basics/group.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Order of an element of a group](../../../orders-and-spectra/element-orders/order-of-an-element.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [No algorithm picks a number outside a recursively enumerable set from distinct numbers at most one of which lies in it](picking-elements-outside-re-sets.md) (Lemma 3.4 of the source, for $k = 1$)
- [Presentations whose only torsion order is two or that are trivial, according to a recursively enumerable set](presentations-with-torsion-order-two.md) (the presentations $\Phi_{n,i}$ for the two distinct numbers $i$ given to Lemma 3.4)
- [Presentation of a free product of presented groups](../../finite-generation-and-presentation/generators-and-relations/free-products-and-amalgams/presentation-of-a-free-product.md) (the free product of these two presentations)
- [The left factor embeds in the free product of two monoids](../../products-extensions-and-words-in-presented-group/the-monoid-presented-by-two-unital-magmas/left-factor-embeds-in-the-free-product.md) and [the right factor embeds in the free product of two monoids](../../products-extensions-and-words-in-presented-group/the-monoid-presented-by-two-unital-magmas/right-factor-embeds-in-the-free-product.md) (an element of order $2$ of a factor keeps order $2$ in the free product, so $2$ is a torsion order of its group)
- [The two factors generate their free product](../../../free-groups/free-products/factors-generate-free-product.md) (with the factor embeddings: when one of the two presentations gives the trivial group, the free product is the other factor)
- [Finite-order elements in a free product of two nontrivial groups](../../finite-generation-and-presentation/generators-and-relations/free-products-and-amalgams/finite-order-elements-of-a-binary-free-product.md) (the torsion word in the free product is conjugate into a factor)

## Expansion

A good expansion adds a page for the search in the source's proof (p. 12): given finite presentations of two groups and a word that represents an element of finite order of their free product, an algorithm finds one of the two factors and an element conjugating the word into it.

## Sources

- M. Chiodo, *Finding non-trivial elements and splittings in groups*, Journal of Algebra 331 (2011), no. 1, 271–284, doi:[10.1016/j.jalgebra.2010.12.013](https://doi.org/10.1016/j.jalgebra.2010.12.013) (not read; unverified); read in arXiv:1002.2786v3, <https://arxiv.org/abs/1002.2786v3>, by the same author with the same title, whose numbering and pagination are used: Definition 6.1 and Lemma 6.5 with its proof (Section 6, pp. 11–12).
