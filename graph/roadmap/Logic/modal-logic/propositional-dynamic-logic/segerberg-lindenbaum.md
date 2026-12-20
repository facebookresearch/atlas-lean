# Lindenbaum's lemma for the Segerberg system

A set $\Gamma$ of PDL formulas is Segerberg-consistent if, for every finite subset of
$\Gamma$, the negation of its conjunction is not derivable in the Segerberg system.
The empty conjunction is $\top$.

Every Segerberg-consistent set $\Gamma$ is contained in an inclusion-maximal consistent
set. Indeed, the union of a nonempty chain of consistent supersets of $\Gamma$ is
consistent: each finite subset of the union lies in one member of the chain. The original
$\Gamma$ bounds the empty chain.

## Depends on

- [Segerberg derivability for PDL](segerberg-derivability.md)

## Proof depends on

- [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)

## Sources

- D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, §7.1, Lemma 7.1(ii), p. 204.
- Cornell CS 6861, [Handout B, *Propositional Dynamic Logic*](https://www.cs.cornell.edu/courses/cs6861/2024sp/Handouts/PDL.pdf), April 6, 2024, §2, p. 5 (consistency of sets of formulas).
