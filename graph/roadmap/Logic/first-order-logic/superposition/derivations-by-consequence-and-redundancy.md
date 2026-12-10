# Superposition runs with consequence and redundant deletion

A run is a sequence $(N_i)_{i\in\mathbb N}$ of clause sets in the fixed ordered equality calculus satisfying two conditions at **every** index. First, $N_i\models N_{i+1}$: every model of all the old clauses satisfies all the new ones. Second, every member of $N_i\setminus N_{i+1}$ is redundant with respect to $N_{i+1}$. The consequence direction alone does not justify deletion. No fairness assumption is part of this definition.

## Depends on

- [Semantic redundancy relative to a clause set](redundancy-of-a-superposition-clause.md)

## Proof depends on

None. This page defines the object or relation above.

## Sources

- U. Waldmann, [*Automated Reasoning II*](https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf), summer term 2024, §3.4, p. 60, the two conditions defining a run.
