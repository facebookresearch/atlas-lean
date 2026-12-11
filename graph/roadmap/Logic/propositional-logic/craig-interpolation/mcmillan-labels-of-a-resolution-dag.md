# McMillan labels of a resolution refutation

Let $A,B$ be sets of clauses and let $\Pi$ be a [resolution refutation of their union](resolution-refutations-with-set-clauses.md). Write $S=\mathrm{vars}(A)\cap\mathrm{vars}(B)$ for the shared variables and $U=\mathrm{vars}(A)\setminus\mathrm{vars}(B)$ for the variables local to $A$. The McMillan labeling assigns one Boolean gate $I_C$ to each vertex $C$ of $\Pi$ in a topological order:

- At a source $C\in A$, $I_C$ is the disjunction of the literals in $C$ whose variable belongs to $S$; the empty disjunction is false. At any other source, $I_C$ is true. Thus a source in both sets uses the first case.
- At a resolution vertex with parents $D,E$ and pivot $x$, set $I_C=I_D\lor I_E$ if $x\in U$, and $I_C=I_D\land I_E$ otherwise. In particular, a shared pivot uses conjunction.

The output is the gate $I_{\varnothing}$. A binary gate refers to its two parent gates; it does not copy the formulas representing them.

## Depends on

- [Resolution refutations with set-valued clauses](resolution-refutations-with-set-clauses.md)

## Proof depends on

None.

## Sources

- K. L. McMillan, [“Interpolation and SAT-Based Model Checking”](https://mcmil.net/pubs/CAV03.pdf), CAV 2003, §2, Definition 2 (global and left-local variables, root labels and resolution labels).
