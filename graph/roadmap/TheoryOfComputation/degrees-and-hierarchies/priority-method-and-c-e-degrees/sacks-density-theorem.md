# Sacks density theorem

The partial order of computably enumerable Turing degrees is dense: strictly between any two c.e. degrees lies a third c.e. degree.

**Theorem (Sacks, 1964).** Turing degrees are the $\equiv_T$-classes, ordered by $\le_T$, with least element $\mathbf{0}$ (the computable sets), join $\mathbf{a} \vee \mathbf{b}$ the degree of $A \oplus B = \{2n : n \in A\} \cup \{2n+1 : n \in B\}$, and $\mathbf{0}'$ the degree of the halting set $K$; a degree is c.e. if it contains a c.e. set. If $\mathbf{a}$ and $\mathbf{b}$ are c.e. degrees with $\mathbf{a} < \mathbf{b}$, then there is a c.e. degree $\mathbf{c}$ with $\mathbf{a} < \mathbf{c} < \mathbf{b}$.

## Expansion

Given c.e. sets $A <_T B$, one builds a c.e. set $C$ and puts $D = A \oplus C$, with $C$ obtained by enumerating elements of $B$ (coding guarantees $D \le_T B$). The requirements are $B \not\le_T D$ (so $D <_T B$) and $C \not\le_T A$ (so $A <_T D$). The first family is met by Sacks's preservation strategy: restrain $C$ to preserve computations $\Phi_e^{D}$ agreeing with $B$, which would otherwise make $B$ computable from $A$. The second family is met by Friedberg–Muchnik-style diagonalization permitted by changes of $B$.

This is an infinite-injury argument: the restraint imposed by a requirement may grow without bound, and one shows by induction that each requirement is met and has finite restraint in the limit, using the hypothesis $B \not\le_T A$ and the coding of $B$-changes.

Key unstated prerequisites needed before this node is ready for formalization:

- C.e. degrees and the join $A \oplus C$ of c.e. sets
- The Friedberg–Muchnik method of diagonalization against oracle computations
- Sacks preservation strategy and the infinite-injury priority method

## Depends on

- [The Friedberg–Muchnik theorem](../friedberg-muchnik.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Σ₁ is the class of recursively enumerable predicates](../arithmetical-hierarchy/sigma-one-eq-re.md)

## Proof depends on

- [The Friedberg–Muchnik theorem](../friedberg-muchnik.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Σ₁ is the class of recursively enumerable predicates](../arithmetical-hierarchy/sigma-one-eq-re.md)

## Sources

- G. E. Sacks, "The recursively enumerable degrees are dense", *Annals of Mathematics* (2) 80 (1964), 300–312, [https://doi.org/10.2307/1970393](https://doi.org/10.2307/1970393) (main theorem).
