# Lifting equations with constants from a central quotient

Fix a group $G$ with a finite generating set $A$ and a subgroup $E$ with a finite generating set $S$. Fix a word on $A^{\pm1}$ for each element of $S$. Assume $[G,G]\subseteq E=[E,E]$ and fix $w\ge1$ bounding the number of commutators in $E$ needed to express any element of $E$. Let $\pi:E\to E/Z(E)$ be the quotient map.

There is a polynomial-time many-one reduction from solvability of finite systems of word equations over $E/Z(E)$ with constants written on $\pi(S)^{\pm1}$ to solvability over $G$ with constants on $A^{\pm1}$. Use explicit lists of words set equal to the identity, with generator labels, signed variable occurrences with binary indices, and list and word delimiters. Use a fixed binary code for the symbols, rejecting malformed inputs.

For a well-formed system the output can retain one variable per distinct input variable, add $2w$ auxiliary variables per retained variable, and use one membership equation per retained variable and $|S|$ commutation equations per input word. Every output solution puts the retained variables in $E$ and projects to an input solution. Every input solution lifts to an output solution.

## Depends on

- [Group](../../group-basics/group.md)
- [Generating sets and subgroups](../../group-basics/generated-subgroup.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Commutator subgroup of a group](../../commutators-and-engel-conditions/commutator-subgroup.md)
- [Commutator width of the derived subgroup](../../commutators-and-engel-conditions/commutator-width/commutator-width.md)
- [Center of a group](../../group-basics/group-center.md)
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)
- [Polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Defining a subgroup by bounded products of ambient commutators](membership-by-bounded-commutator-products.md)
- [The center as an intersection of centralizers of generators](center-as-an-intersection-over-generators.md)

## Expansion

Check the source for the generating sets and the coefficient encoding. To use another presentation of the quotient, specify fixed lifts for its generator symbols; an abstract isomorphism alone is not a procedure on arbitrary encodings.

## Sources

- J. Morita and E. Plotkin, *Elementary equivalence of Kac-Moody groups*, arXiv:2103.04575v3 (2023). The conditional statement is derived in the contributing change.
