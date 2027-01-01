# Signed clauses and many-valued resolution

For a nonempty finite truth-value set $V$, a *signed literal* is a pair $S : A$ consisting of a sign $S \subseteq V$ and a first-order atomic formula $A$; a *signed clause* is a finite disjunction of signed literals, and *many-valued resolution* derives new signed clauses by intersecting signs on unifiable atoms.

Under a first-order $V$-interpretation $\mathcal{I}$ and variable assignment $\mu$, a signed literal $S : A$ is satisfied by $(\mathcal{I}, \mu)$ if $\mathcal{I}_{\mu}(A) \in S$. A signed clause $C = (S_1 : A_1) \vee \dots \vee (S_n : A_n)$ is satisfied by $(\mathcal{I}, \mu)$ if at least one literal $S_i : A_i$ is satisfied; the empty clause $\square$ ($n = 0$) is never satisfied, and any literal with empty sign $\emptyset : A$ is semantically equivalent to falsehood and may be omitted.

Given two variable-disjoint signed clauses $C_1 \vee (S_1 : A_1)$ and $C_2 \vee (S_2 : A_2)$ where $A_1$ and $A_2$ have a most general unifier $\sigma$, the *binary signed resolution rule* derives

$$(C_1 \vee C_2)\sigma \vee ((S_1 \cap S_2) : A_1\sigma),$$

omitting the last literal whenever $S_1 \cap S_2 = \emptyset$. Given a clause $C \vee (S_1 : A_1) \vee (S_2 : A_2)$ where $A_1$ and $A_2$ admit a most general unifier $\sigma$, the *signed factoring (merging) rule* derives

$$C\sigma \vee ((S_1 \cup S_2) : A_1\sigma).$$

For $|V| = 2$ with singleton signs $\{\mathrm{t}\}$ and $\{\mathrm{f}\}$, binary signed resolution on opposite signs specializes to classical Robinson resolution.

## Depends on

- [Strongly finite logics and logical matrices](strongly-finite-logics-and-logical-matrices.md)

## Proof depends on

None.

## Sources

- M. Baaz and C. G. Fermüller, "Resolution-Based Theorem Proving for Many-Valued Logics", *Journal of Symbolic Computation* 19(4), 1995, pp. 353–391, [DOI 10.1006/jsco.1995.1022](https://doi.org/10.1006/jsco.1995.1022), Sections 2 and 3.
- R. Hähnle, *Automated Deduction in Multiple-Valued Logics*, Oxford University Press, 1993, [Oxford University Press](https://global.oup.com/academic/product/automated-deduction-in-multiple-valued-logics-9780198539896), Chapter 3.
