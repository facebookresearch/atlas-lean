# Redundancy of a superposition clause

For a clause set $N$, let $G_\Sigma(N)$ be all its ground instances. A clause $C$ is redundant with respect to $N$ if for **every** ground instance $B$ of $C$, the set of ground clauses $D\in G_\Sigma(N)$ strictly smaller than $B$ semantically entails $B$. Entailment ranges over all nonempty structures for the fixed equality signature. When both $C$ and all members of $N$ are ground, the test is simply whether the strictly smaller members of $N$ entail $C$. Write $\mathrm{Red}(N)$ for the clauses passing this test; $C$ need not belong to $N$.

## Depends on

- [The well-founded ground clause ordering](superposition-calculus.md)

## Proof depends on

None. This page defines the object or relation above.

## Sources

- U. Waldmann, [*Automated Reasoning II*](https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf), summer term 2024, §3.3, p. 53, definitions of ground redundancy and redundancy through ground instances.
