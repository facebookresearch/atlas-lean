# Derivability in CommACTω is in Π⁰₁

The set of sequents derivable in $\mathbf{CommACT}_\omega$ belongs to the arithmetical class $\Pi^0_1$.

Fix a coding of the sequents of [$\mathbf{CommACT}_\omega$](../infinitary-commutative-action-logic-calculus.md) by natural numbers, computable in both directions.

**Theorem (Kuznetsov).** The predicate "$n$ codes a sequent derivable in $\mathbf{CommACT}_\omega$" is in the [arithmetical class $\Pi_1$](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md).

The page assumes the coding of sequents, a bijection with $\mathbb{N}$ computable in both directions with the variables indexed by $\mathbb{N}$.

## Depends on

- [The infinitary calculus CommACTω](../infinitary-commutative-action-logic-calculus.md)
- [The arithmetical class $\Pi_n$](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Star elimination for CommACTω](star-elimination.md)
- [Approximations of a sequent](approximations-of-a-sequent.md)
- [Derivability of sequents without negative stars is decidable](sequents-without-negative-stars-are-decidable.md)

## Remarks

The source fixes no coding of sequents; the page adds the assumption above.

The source's claims beyond the statement above. The proof of Theorem 5 uses Theorem 4 to reduce the derivability of a sequent to that of all of its $n$-th approximations, each of which is decidable, and obtains the class $\Pi^0_1$ from the universal quantifier over $n$ (p. 8).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.2, Theorem 5 and its proof, pp. 7–8.
