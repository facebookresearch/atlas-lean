# Fairness of a superposition run

Let $(N_i)$ be a run with persistent limit $N_\infty$. The run is fair if for every ordered inference with premises in $N_\infty\setminus\mathrm{Red}(N_\infty)$ there exists a stage $i$ at which its conclusion belongs to $N_i\cup\mathrm{Red}(N_i)$. The stage may depend on the inference. It is enough that the conclusion be redundant there; the condition does not require it to be explicitly inserted or retained. Use the same clause representations and the same inference instances when testing fairness and saturation.

## Depends on

- [Persistent limit of the run](persistent-limit-of-a-superposition-run.md)
- [Redundancy at a specified stage or limit](redundancy-of-a-superposition-clause.md)
- [Permitted inference instances](superposition-calculus.md)

## Proof depends on

None. This page defines the object or relation above.

## Sources

- U. Waldmann, [*Automated Reasoning II*](https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf), summer term 2024, §3.4, p. 61, immediately before Lemma 3.16.
