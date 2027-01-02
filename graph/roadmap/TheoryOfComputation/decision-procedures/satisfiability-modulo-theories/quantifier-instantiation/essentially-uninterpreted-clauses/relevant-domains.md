# Relevant domains of a clause set

Fix a type $\sigma$ of sorts, a many-sorted first-order signature $L$ over $\sigma$, a family $V = (V_s)_{s \in \sigma}$ of free-variable types, an uninterpreted-symbol partition $U$ of $L$, and a finite list $F = (C_0, \dots, C_{m-1})$ of clauses over $(L, V)$.

For any seed domain family $\mathrm{seeds}$ on the slots of $F$, the *least solution* with seeds $\mathrm{seeds}$ is the pointwise intersection of all solutions of the [set-constraint system](set-constraint-system.md) for $(F, U, \mathrm{seeds})$. Let $D_0$ be the *initial least solution*, obtained by taking $\mathrm{seeds}(j) = \emptyset$ for every slot $j$.

A slot is *active* with respect to $U$ if either it is a clause-variable slot $(k, x)$ such that $x$ occurs at some site in $C_k$, or it is an argument-position slot $p$ whose owning function or relation symbol is uninterpreted under $U$. Fix a *seed choice* $a$ assigning to every sort $s \in \sigma$ and every slot $j$ of sort $s$ a nullary function symbol $a(j)$ of sort $s$ in the seeded signature $L^+$ (an original constant of $L$, or the fresh nullary symbol added at sort $s$ when $L$ has no constant of sort $s$). Define the augmented seed family $\mathrm{addedSeeds}(j)$ to be the singleton $\{a(j)\}$ (as a closed term of $L^+$) when $j$ is active and $D_0(j) = \emptyset$, and $\emptyset$ otherwise.

The *relevant domains* of $F$ for $(U, a)$ form the least solution of the set-constraint system with seeds $\mathrm{addedSeeds}$.

Inactive slots (variables that do not occur in their clause, and argument positions of interpreted symbols) receive no seed. If $F$ is empty, there are no clause-variable slots, while uninterpreted argument-position slots still receive their chosen seed constants. The definition does not require $F$ to be essentially uninterpreted.

## Related topics

- [Set-constraint system for a clause set](set-constraint-system.md)
- [Ground instantiation of a clause set](ground-instantiation.md)
- [Seed exists](../../seed-exists.md) (every sort admits a seed constant in $L^+$)
- [Least Domains solution](../../least-domains-solution.md) (the pointwise intersection is itself a solution)
- [Least Domains le](../../least-domains-le.md) (the pointwise intersection is contained in every solution)
- [Initial Domains le relevant Domains](../../initial-domains-le-relevant-domains.md) (adding seeds preserves $D_0$)
- [Relevant Domains nonempty](../../relevant-domains-nonempty.md) (every active slot is nonempty in the relevant domains)

## Sources

- [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability Modulo Theories* (authors' copy, Section 3, least solution of $\Delta_F$ and extra constant constraints $a \in S$ ensuring nonemptiness, pp. 4–5)][ge2009complete]. Passing the choice of seed constants explicitly as a parameter and seeding only active slots left empty by the unaugmented least solution are conventions of the formalization.

[ge2009complete]: https://leodemoura.github.io/files/ci.pdf
