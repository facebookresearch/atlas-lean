# Derivability of sequents without negative stars is decidable

Whether a sequent with no negative occurrence of the Kleene star is derivable in $\mathbf{CommACT}_\omega$ is decidable.

Call an occurrence of a subformula in a sequent of [$\mathbf{CommACT}_\omega$](../infinitary-commutative-action-logic-calculus.md) *positive* or *negative* as follows: the succedent is a positive occurrence and each formula of the antecedent a negative one; in an occurrence of $A \multimap B$, the occurrence of $A$ has the opposite sign and that of $B$ the same sign; in an occurrence of $A \cdot B$, $A \vee B$, $A \wedge B$ or $A^*$, the occurrences of $A$ and $B$ have the same sign. Fix a coding of sequents by natural numbers, computable in both directions.

**Lemma (Kuznetsov).** The predicate "$n$ codes a sequent that has no negative occurrence of a formula of the form $A^*$ and is derivable in $\mathbf{CommACT}_\omega$" is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes the coding of sequents, a bijection with $\mathbb{N}$ computable in both directions with the variables indexed by $\mathbb{N}$, and the reading of "negative occurrence" above.

## Depends on

- [The infinitary calculus CommACTω](../infinitary-commutative-action-logic-calculus.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Cut elimination for CommACTω](cut-elimination.md)

## Remarks

"Each $n$-th approximation, in its turn, is a sequent without negative occurrences of $^*$, that is, its derivation in $\mathbf{CommACT}_\omega$ is always finite (does not use $*L$). For such sequents, the derivability problem is decidable by exhausting proof search, since all rules, except $*L$, reduce the complexity of the sequent (when looking upwards)." (proof of Theorem 5, p. 8). The source defines neither the polarity of occurrences nor a coding of sequents; the page adds both, and its polarity is the one that the maps $N_n$ and $P_n$ of [approximations of a sequent](approximations-of-a-sequent.md) follow.

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.2, proof of Theorem 5, p. 8.
