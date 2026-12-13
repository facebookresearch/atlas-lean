# Derivability in CommACTω is in Π⁰₁

The set of sequents derivable in $\mathbf{CommACT}_\omega$ belongs to the arithmetical class $\Pi^0_1$.

Fix a coding of the sequents of [$\mathbf{CommACT}_\omega$](../infinitary-commutative-action-logic-calculus.md) by natural numbers, computable in both directions.

**Theorem (Kuznetsov).** The predicate "$n$ codes a sequent derivable in $\mathbf{CommACT}_\omega$" is in the [arithmetical class $\Pi_1$](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md).

The page assumes the coding of sequents, a bijection with $\mathbb{N}$ computable in both directions with the variables indexed by $\mathbb{N}$.

## Depends on

- [The infinitary calculus CommACTω](../infinitary-commutative-action-logic-calculus.md)
- [The arithmetical class $\Pi_n$](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Star elimination for CommACTω](star-elimination.md)
- [Approximations of a sequent](approximations-of-a-sequent.md)
- [Derivability of sequents without negative stars is decidable](sequents-without-negative-stars-are-decidable.md)

## Remarks

"By Theorem 4, derivability of a sequent is reduced to derivability of all its $n$-th approximations. … The “$\forall n$” quantifier yields $\Pi_1^0$." (proof of Theorem 5, p. 8). The source fixes no coding of sequents; the page adds the assumption above.

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.2, Theorem 5 and its proof, pp. 7–8.
