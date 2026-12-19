# Boundedness of primes by the $q$-part of local degrees

Let $H$ be a number field, $L/H$ an algebraic extension and $q$ a rational prime. A prime of a number field is a nonzero prime ideal of its ring of integers. In a tower $H\subseteq M\subseteq K\subseteq L$ with $M,K$ number fields, a prime $\mathfrak Q$ of $K$ lies over $\mathfrak P$ of $M$ if it contracts to $\mathfrak P$. A prime of $M$ ramifies in $K$ when a prime above it has ramification index greater than one. Put

$$
d(\mathfrak Q/\mathfrak P)=e(\mathfrak Q/\mathfrak P)f(\mathfrak Q/\mathfrak P),
$$

where $e$ is the exponent of $\mathfrak Q$ in $\mathfrak P\mathcal O_K$ and $f$ is the degree of the residue field extension $(\mathcal O_K/\mathfrak Q)/(\mathcal O_M/\mathfrak P)$.

Fix a prime $\mathfrak p$ of $H$. In the following conditions $M,K$ range over the finite stages above, and $\mathfrak Q$ lies over $\mathfrak P$ over $\mathfrak p$.

- The prime $\mathfrak p$ is **$q$-bounded** in $L$ if there exists $M$ such that for every $K$ containing $M$ there is some such pair $\mathfrak P,\mathfrak Q$ with $q\nmid d(\mathfrak Q/\mathfrak P)$.
- It is **completely $q$-bounded** if there exists $M$ such that for every $K$ containing $M$ and every such pair, $q\nmid d(\mathfrak Q/\mathfrak P)$.
- It is **hereditarily $q$-bounded** if every prime above it at every finite stage $M$, including $H$, is $q$-bounded in $L$ with base $M$.

The extension $L/H$ is called $q$-bounded if every prime of $H$ is hereditarily $q$-bounded and every prime of $H$ above $q$ is completely $q$-bounded.

## Depends on

- [Number fields and the integral closure of $\mathbb Z$](../number-fields-embeddings/ring-of-integers.md)
- [Prime ideal of a commutative ring](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Degree of a field extension](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [Algebraic extension](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md)

## Sources

- A. Shlapentokh, [*First-order decidability and definability of integers in infinite algebraic extensions of the rational numbers*](https://doi.org/10.1007/s11856-018-1708-y), *Israel Journal of Mathematics* **226** (2018), 579–633. Locations in [arXiv:1307.0743v3](https://arxiv.org/pdf/1307.0743v3): Notation 4.1 and Definition 4.2, pp. 16–17. The first clause negates the definition of an unbounded prime.
