# Equivalence, transitivity and compatibility of the unconstrained LCTRS recursive path ordering

Let $\equiv$, $>$, and $\ge$ be the [unconstrained equivalence and ordering for the LCTRS recursive path ordering](unconstrained-rpo-equivalence-and-ordering.md) on $\mathcal T(\mathcal F, \mathcal V)$ defined from well-founded strict partial orderings $>_\iota$ on $\mathcal I_\iota$ for all theory sorts $\iota$ and a well-founded strict partial ordering $\triangleright$ on $\mathcal F_{te} \setminus \mathcal F_{th}$. Then:

1. $\equiv$ is an [equivalence relation](../../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md) on $\mathcal T(\mathcal F, \mathcal V)$: it is reflexive, symmetric and transitive.
2. For all terms $s, t, q \in \mathcal T(\mathcal F, \mathcal V)$, if $s \ge t$ and $t \ge q$ and at least one of $s > t$ or $t > q$ holds, then $s > q$. In particular, $>$ is transitive, $> \cdot \equiv\ \subseteq\ >$, and $\equiv \cdot >\ \subseteq\ >$.

## Depends on

- [Unconstrained equivalence and ordering for the LCTRS recursive path ordering](unconstrained-rpo-equivalence-and-ordering.md)
- [Equivalence relation](../../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)

## Proof depends on

None.

## Sources

- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Appendix A.3, Lemma 6 and its proof, pp. 24–25.
