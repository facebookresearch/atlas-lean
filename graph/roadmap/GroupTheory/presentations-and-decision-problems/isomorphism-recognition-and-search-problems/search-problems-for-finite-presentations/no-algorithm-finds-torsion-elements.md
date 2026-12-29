# No algorithm finds a torsion element of a finitely presented group from one of its torsion orders

Write $W(X)$ for the set of words over $X \cup X^{-1}$ and $|g|$ for the [order](../../../orders-and-spectra/element-orders/order-of-an-element.md) of an element $g$ of a group, which is $0$ for an element of infinite order. An element $g$ is a *torsion element* if it has finite order $|g| \ge 2$, and $\mathrm{TorOrd}(G)$ is the set of the orders of the torsion elements of a group $G$.

**Lemma (Chiodo).** No algorithm takes as input a finite presentation $P = \langle X \mid R \rangle$ whose [group](../../../group-basics/group.md) $\overline{P}$ has torsion, together with some $n \in \mathrm{TorOrd}(\overline{P})$, and always outputs a word $w \in W(X)$ that represents a torsion element of $\overline{P}$, whether of order $n$ or of another order.

Here $\overline{P}$ is the [group given by the generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md) of $P$. Fix an effective encoding of the inputs $(P, n)$, where the generators of $P$ are taken from a fixed countable alphabet, its finite relator set $R$ is coded as a list of words and $n$ is a natural number, and of the output words $w \in W(X)$; the sets $X$ and $R$ may be empty. An algorithm for this search problem is a single machine that halts with a correct output on every input $(P, n)$ such that $\overline{P}$ has torsion and $n \in \mathrm{TorOrd}(\overline{P})$; nothing is required of it on other inputs, since the source's algorithms are partial (pp. 1–2; Lemma 3.4, p. 7).

## Depends on

- [Group](../../../group-basics/group.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Order of an element of a group](../../../orders-and-spectra/element-orders/order-of-an-element.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finite-order elements in a free product of two nontrivial groups](../../finite-generation-and-presentation/generators-and-relations/free-products-and-amalgams/finite-order-elements-of-a-binary-free-product.md) (the torsion word in a free product of two presentations; when one of them presents the trivial group, the product is the other one)

## Expansion

A good expansion adds pages for the results the source's proof of Lemma 6.5 (pp. 11–12) rests on:

- Lemma 3.4 (p. 7): for the recursively enumerable sets $W_n$, no algorithm takes $n$ and $x_0, \ldots, x_k$ with at most one $x_i$ in $W_n$ and outputs some $x_i$ outside $W_n$; the source proves it with the [s-m-n theorem](../../../../TheoryOfComputation/computability/exists-computable-code.md) and [Kleene's recursion theorem](../../../../TheoryOfComputation/computability/kleene-s-recursion-theorem/README.md);
- Theorem 2.6 (p. 6): the uniform construction, from Boone's groups and Gordon's version of the Adian–Rabin construction, of finite presentations $\Pi_{m,n}$ of torsion-free groups that are trivial exactly when $n \in W_m$;
- Theorem 2.4 (pp. 5–6): Gordon's version of the Adian–Rabin construction, which turns a finite presentation $P$ and a word $w$ into a finite presentation $P(w)$ into which $P$ embeds when $w$ is non-trivial and which presents the trivial group otherwise, with Corollary 2.5 (p. 6) on the generators of a non-trivial $P(w)$;
- the recursive search (p. 12) that finds a factor of the free product into which the torsion word is conjugated;
- the presentations $\Phi_{n,i}$ of Definition 6.4 (p. 11), whose groups have the torsion orders $\{2\}$ when $i \notin W_n$ and are trivial when $i \in W_n$.

## Sources

- M. Chiodo, *Finding non-trivial elements and splittings in groups*, Journal of Algebra 331 (2011), no. 1, 271–284, doi:[10.1016/j.jalgebra.2010.12.013](https://doi.org/10.1016/j.jalgebra.2010.12.013) (not read; unverified); read in arXiv:1002.2786v3, <https://arxiv.org/abs/1002.2786v3>, by the same author with the same title, whose numbering and pagination are used: Definition 6.1 and Lemma 6.5 with its proof (Section 6, pp. 11–12).
