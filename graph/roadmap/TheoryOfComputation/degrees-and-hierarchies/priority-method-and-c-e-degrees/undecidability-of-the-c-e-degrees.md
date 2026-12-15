# Harrington–Shelah undecidability of the c.e. degrees

The first-order theory of the partial order of computably enumerable Turing degrees is undecidable.

**Theorem (Harrington and Shelah, 1982).** Turing degrees are the $\equiv_T$-classes, ordered by $\le_T$, with least element $\mathbf{0}$ (the computable sets), join $\mathbf{a} \vee \mathbf{b}$ the degree of $A \oplus B = \{2n : n \in A\} \cup \{2n+1 : n \in B\}$, and $\mathbf{0}'$ the degree of the halting set $K$; a degree is c.e. if it contains a c.e. set. Let $\mathcal{R} = (R, \le)$ be the partial order of c.e. degrees. The set of first-order sentences in the language $\{\le\}$ true in $\mathcal{R}$ is not computable.

## Expansion

The proof interprets, with parameters, a hereditarily undecidable theory in $\mathcal{R}$: one shows that for suitable c.e. degrees the structure they code (via first-order definable relations over degree parameters, such as partial orders defined from antichains and their joins) can realize every finite partial order, uniformly in the parameters. Since the theory of all finite partial orders is hereditarily undecidable, so is the theory of $\mathcal{R}$. The coding uses infinite-injury and $0'''$ priority constructions to build degrees realizing arbitrary finite partial orders together with definable relations recognizing them.

Key unstated prerequisites needed before this node is ready for formalization:

- Interpretations with parameters and hereditary undecidability
- Undecidability of the theory of finite partial orders
- Infinite-injury constructions of c.e. degrees realizing coded structures

## Depends on

- [The Friedberg–Muchnik theorem](../friedberg-muchnik.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [The theory of the primitive recursive m-degrees of computable sets is hereditarily undecidable](../the-theory-of-the-primitive-recursive-m-degrees.md)

## Proof depends on

- [The Friedberg–Muchnik theorem](../friedberg-muchnik.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [The theory of the primitive recursive m-degrees of computable sets is hereditarily undecidable](../the-theory-of-the-primitive-recursive-m-degrees.md)

## Sources

- L. A. Harrington and S. Shelah, "The undecidability of the recursively enumerable degrees", *Bulletin of the American Mathematical Society (N.S.)* 6 (1982), 79–80, [https://doi.org/10.1090/S0273-0979-1982-14970-9](https://doi.org/10.1090/S0273-0979-1982-14970-9) (main theorem).
