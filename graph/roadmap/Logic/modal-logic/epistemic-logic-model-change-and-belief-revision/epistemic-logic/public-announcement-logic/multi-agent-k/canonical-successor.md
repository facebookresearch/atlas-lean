# The successor lemma for multi-agent K

Let $A$ be a finite nonempty set of $n$ agents and $P$ a nonempty set of propositional letters. Let $X$ be a world of the [canonical model](canonical-model.md) of $K_n$ over $A,P$. For each $a\in A$ and each [basic modal formula](../pal-formulas.md) $F$,

$$
K_a F\notin X\quad\Longrightarrow\quad
\exists Y,\quad X R_a^c Y\ \text{ and }\ \neg F\in Y.
$$

The witness $Y$ is a maximal consistent extension of

$$
\{G: K_a G\in X\}\cup\{\neg F\}.
$$

## Depends on

- [Formulas of public announcement logic (basic modal fragment)](../pal-formulas.md)
- [Consistency in multi-agent K](consistency.md)
- [The canonical model of multi-agent K](canonical-model.md)

## Proof depends on

- [Hilbert derivability in multi-agent K](derivability.md)
- [Lindenbaum's lemma for multi-agent K](maximal-extension.md)
- [Boolean membership laws for multi-agent K](boolean-membership.md)

## Sources

- J. Y. Halpern and Y. Moses, [*A guide to completeness and complexity for modal logics of knowledge and belief*](https://www.cs.cornell.edu/home/halpern/papers/guide.pdf), *Artificial Intelligence* 54 (1992), authors' version of October 2, 1996, proof of Theorem 2.3 (pp. 7–8, maximal extension and the finite inconsistency argument in the modal case). Their axiom A2 (p. 6) puts the two premises of distribution in a conjunction.
- H. van Ditmarsch, J. Y. Halpern, W. van der Hoek and B. Kooi, [*An Introduction to Logics of Knowledge and Belief*](https://arxiv.org/abs/1503.00806v1), in *Handbook of Epistemic Logic*, College Publications, 2015, Definition 1.15 (p. 32, distribution with nested implications) and §1.2.5 (p. 39, the successor in the modal step of the truth lemma).
