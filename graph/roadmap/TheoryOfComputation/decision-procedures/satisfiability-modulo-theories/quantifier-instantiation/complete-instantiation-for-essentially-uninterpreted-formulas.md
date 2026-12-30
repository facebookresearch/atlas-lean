# Complete instantiation for essentially uninterpreted formulas

Let $F$ be an [essentially uninterpreted](essentially-uninterpreted-clauses/essentially-uninterpreted-clause-set.md) set of clauses over a background theory $T$, and let $F^*$ be its [ground instantiation](essentially-uninterpreted-clauses/ground-instantiation.md) by the augmented least solution of $\Delta_F$ (the [relevant domains](essentially-uninterpreted-clauses/relevant-domains.md), obtained by augmenting $\Delta_F$, for every active slot left empty by its unaugmented least solution, namely each clause variable occurring in its clause and each argument position of an uninterpreted symbol, by a constraint $a \in A_{f,j}$ or $a \in S_{k,i}$ for a constant $a$ of the right sort, a fresh constant if there is none, and taking the least solution of the augmented system, in which every active domain is nonempty while inactive slots receive no seed). Then $F$ and $F^*$ are equisatisfiable modulo $T$.

1. The augmented least solution of $\Delta_F$ is finite if and only if $\Delta_F$ is stratified.
2. Hence, for $F$ in the finite essentially uninterpreted fragment, satisfiability modulo $T$ reduces to satisfiability of the finite ground set $F^*$, which a decision procedure for ground formulas modulo $T$ decides.

Without the seeding step the unaugmented least solution can be empty: for the clauses $P(x)$ and $\neg P(y)$ it gives no instance at all. The seed must be a constant, not an arbitrary ground term: with the clauses $P(x)$ and $Q(g(b))$ and the constants $a$ and $b$, the seed $g(a)$ for the set of $x$ would give the instance $P(g(a))$ although $a$ is not in the set for the argument of $g$, which [the projection lemma](relevant-domain-instantiation-preserves-ground-terms.md) for the instantiation needs.

The background theory $T$ is over the interpreted symbols only, so it does not constrain the uninterpreted ones. The theorem fails for the theory of all expansions of the integers by arbitrary functions, which restricts the interpretations of the uninterpreted symbols: for instance, it implies that the range of a strictly increasing function has no supremum.

**Proof.** $F^*$ consists of ground instances of $F$. Conversely, if $M$ is a model of $F^*$ and some clause $C_k$ failed in its $\pi$-extension $M^\pi$ under $\vec v$, then by [the projection lemma](relevant-domain-instantiation-preserves-ground-terms.md) it fails in $M$ under $\pi_k(\vec v)$, whose components are values of terms $r$ in the sets $S_{k,i}$, so the instance $C_k[\vec r]$ of $F^*$ fails in $M$.

## Depends on

- [Essentially uninterpreted clause set](essentially-uninterpreted-clauses/essentially-uninterpreted-clause-set.md)
- [Set-constraint system for a clause set](essentially-uninterpreted-clauses/set-constraint-system.md)
- [Relevant domains of a clause set](essentially-uninterpreted-clauses/relevant-domains.md)
- [Ground instantiation of a clause set](essentially-uninterpreted-clauses/ground-instantiation.md)
- [Finite essentially uninterpreted fragment](essentially-uninterpreted-clauses/finite-essentially-uninterpreted-fragment.md)
- [Stratified set-constraint system](essentially-uninterpreted-clauses/stratified-set-constraints.md)

## Proof depends on

- [Projection models agree with models of the instantiation](relevant-domain-instantiation-preserves-ground-terms.md)
- [Relevant Domains nonempty](../relevant-domains-nonempty.md)

## Sources

- [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability Modulo Theories* (authors' copy, Section 3: extra constant constraints $a \in S$ ensuring nonemptiness on p. 4; Proposition 1 and Lemma 1 on p. 5; Theorem 1 and its proof, Proposition 2 on finiteness and stratification, and the decision-procedure remark on p. 6; Example 3 and the remark on the theory of all expansions of the integers on pp. 7–8)][ge2009complete]; published in *Computer Aided Verification (CAV 2009)*, LNCS 5643, Springer, 2009, pp. 306–320 (not read; unverified).

[ge2009complete]: https://leodemoura.github.io/files/ci.pdf
