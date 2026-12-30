# No algorithm finds embeddings between finitely presented groups

No algorithm takes finite presentations $P$ and $Q$ such that the group of $P$ embeds in the group of $Q$, and outputs an explicit map on generators that extends to such an embedding.

**Theorem (Chiodo).** No algorithm takes as input two finite presentations $P = \langle X \mid R \rangle$ and $Q = \langle Y \mid S \rangle$ for which $\overline{P}$ embeds in $\overline{Q}$, and always outputs a map $\theta\colon X \to W(Y)$ that extends to an injective [homomorphism](../../../semigroups-and-monoids/group-homomorphism.md) $\overline{\theta}\colon \overline{P} \to \overline{Q}$.

Here $W(X)$ is the set of words over $X \cup X^{-1}$, a finite presentation $P = \langle X \mid R \rangle$ has finite sets $X$ and $R \subseteq W(X)$, and $\overline{P}$ is the [group given by these generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md). Fix an effective encoding of the inputs $(P, Q)$, pairs of finite presentations whose generators are taken from a fixed countable alphabet and whose finite relator sets are coded as lists of words, and of the outputs $\theta$, each given by the list of the words $\theta(x)$ for $x \in X$; the sets $X$, $R$, $Y$ and $S$ may be empty. An algorithm for this search problem is a single machine that halts with a correct output on every pair $(P, Q)$ for which $\overline{P}$ embeds in $\overline{Q}$; nothing is required of it on other pairs, since the source's algorithms are partial (pp. 1–2; Lemma 3.4, p. 7). The theorem says that no such machine exists.

## Depends on

- [Group](../../../group-basics/group.md)
- [Group homomorphism](../../../semigroups-and-monoids/group-homomorphism.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [No algorithm finds a torsion element of a finitely presented group from one of its torsion orders](finding-torsion-elements-is-unsolvable.md) (Lemma 6.5 of the source)
- [Presentation of a cyclic group](../../presentations-of-standard-groups/presentation-of-a-cyclic-group.md) (the group of $\langle t \mid t^n \rangle$ is cyclic of order $n$)
- [Homomorphisms out of a presented group (von Dyck's theorem)](../../finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md) (sending $t$ to an element of order $n$)
- [The order of the image of an element divides its order](../../../orders-and-spectra/element-orders/order-of-the-image-of-an-element-divides-its-order.md) (the image of $t$ has finite order)
- [The integer powers of a group element that equal the identity are the multiples of its order](../../../orders-and-spectra/element-order-divides-exponent.md) (for the injectivity of $t \mapsto g$ and for the order $n$ of the image of $t$)

## Sources

- M. Chiodo, *Finding non-trivial elements and splittings in groups*, Journal of Algebra 331 (2011), no. 1, 271–284, doi:[10.1016/j.jalgebra.2010.12.013](https://doi.org/10.1016/j.jalgebra.2010.12.013) (not read; unverified); read in arXiv:1002.2786v3, <https://arxiv.org/abs/1002.2786v3>, by the same author with the same title, whose numbering and pagination are used: Theorem 6.6 and its proof (Section 6, p. 12).
