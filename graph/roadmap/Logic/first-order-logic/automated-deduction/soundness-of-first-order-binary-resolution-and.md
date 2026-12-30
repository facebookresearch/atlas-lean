# Soundness of first-order binary resolution and factoring

A clause is a finite multiset of positive or negative relational atoms, read as a universally closed disjunction in a nonempty structure. Variables are indexed by natural numbers. The empty disjunction is false.

- **Binary resolution.** Let $C_1 \vee L_1$ and $C_2 \vee \neg L_2$ be clauses with no variables in common, and $\sigma$ a most general unifier of the atoms $L_1$ and $L_2$. Their binary resolvent $\sigma(C_1 \vee C_2)$ is a logical consequence of the two clauses.
- **Factoring.** If $L$ and $L'$ are two literal occurrences of the same sign in $C \vee L \vee L'$ and $\sigma$ is a most general unifier of their atoms, the factor $\sigma(C \vee L)$ is a logical consequence of the clause.
- **Refutation.** If the empty clause has a finite derivation from a possibly infinite set $S$ of clauses by binary resolution, factoring and permutations of variables, then $S$ is unsatisfiable.

## Sources

- U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics, 2019/20, Section 3.11, the general resolution calculus and Proposition 3.32, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>
- J. A. Robinson, "A machine-oriented logic based on the resolution principle", *Journal of the ACM* 12(1):23–41, 1965
- M. Fitting, *First-Order Logic and Automated Theorem Proving*, 2nd ed., Springer, 1996
