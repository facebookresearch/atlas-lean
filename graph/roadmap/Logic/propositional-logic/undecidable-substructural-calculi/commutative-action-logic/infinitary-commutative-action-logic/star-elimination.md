# Star elimination for CommACTω

A sequent is derivable in $\mathbf{CommACT}_\omega$ exactly when all its approximations are.

**Theorem (Kuznetsov, after Palka).** A sequent is derivable in [$\mathbf{CommACT}_\omega$](../infinitary-commutative-action-logic-calculus.md) if and only if, for every $n \in \mathbb{N}$, its $n$-th approximation, as defined on [approximations of a sequent](approximations-of-a-sequent.md), is derivable in $\mathbf{CommACT}_\omega$.

## Depends on

- [The infinitary calculus CommACTω](../infinitary-commutative-action-logic-calculus.md)
- [Approximations of a sequent](approximations-of-a-sequent.md)

## Proof depends on

- [A formula lies between its approximations](formula-between-its-approximations.md)
- [Approximations are monotone in their index](approximations-are-monotone.md)
- [Cut elimination for CommACTω](cut-elimination.md)

## Remarks

The source's claims beyond the statement above. The source presents the theorem as an analogue of Theorem 5.1 of Palka [18] (Section 2.2, p. 6), where [18] is E. Palka, *An infinitary sequent system for the equational theory of ∗-continuous action lattices*, Fundamenta Informaticae 78(2):295–309, 2007. The direction from the approximations to the sequent is proved by induction on the rank of the sequent, the sequence $(c_0, c_1, \ldots)$ in which $c_i$ counts the subformulas of complexity $i$, ordered anti-lexicographically (pp. 6–7).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.2, Theorem 4 and its proof, pp. 6–7.
