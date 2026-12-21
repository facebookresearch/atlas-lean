# A finite quotient preserving all divisors of a nonzero element

Let $S$ be a semigroup with zero $0$ and let $w \in S$ be nonzero. Suppose that the set

$$
D(w)=\{b\in S : w=xby \text{ for some } x,y\in S^1\}
$$

is finite, where $S^1$ denotes $S$ with an identity adjoined if necessary. In particular, the definition allows a divisor at either end of a product or the whole product itself.

Then $J=S\setminus D(w)$ contains $0$ and is a two-sided ideal: if $s\in J$ and $t\in S$, then $st,ts\in J$. The equivalence relation on $S$ that identifies $s$ and $t$ precisely when $s=t$ or both lie in $J$ is a semigroup congruence. Its quotient, the Rees quotient $S/J$, has exactly $|D(w)|+1$ elements. The quotient map is injective on $D(w)$ and sends $w$ and $0$ to distinct elements.

## Depends on

- [Zero and two-sided divisibility](nilpotent-and-0-simple-finite-semigroups.md)
- [Multiplication-compatible equivalence relations](../congruences-and-quotients-of-monoids/multiplication-compatible-equivalence-relations.md)

## Proof depends on

- [Equality of quotient classes](../congruences-and-quotients-of-monoids/when-two-elements-give-the-same-quotient-class.md)

## Sources

- Mark Sapir, *Minsky Machines and Algorithmic Problems*, LNCS 9300, Springer, 2015, pp. 273–292, read as [arXiv:1504.07736v1](https://arxiv.org/abs/1504.07736v1), §5, p. 8, last paragraph, for the Rees quotient by the nondivisors of an input word. The general statement for arbitrary $S$ with zero, including the exact cardinality and allowing empty contexts, is derived here.
