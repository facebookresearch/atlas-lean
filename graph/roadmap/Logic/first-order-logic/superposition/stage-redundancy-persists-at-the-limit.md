# Redundancy at a stage persists at the limit

For every run $(N_i)$ and every stage $i$, a clause redundant with respect to $N_i$ is redundant with respect to the persistent limit $N_\infty$. No fairness assumption is needed.

## Proof sketch

Let $U$ be the union of all stage sets. Enlarging a set preserves redundancy because every original smaller ground premise remains available. In particular $\mathrm{Red}(N_i)\subseteq\mathrm{Red}(U)$. Each clause of $U\setminus N_\infty$ occurs and is later absent, so at some step it is deleted. It is redundant relative to the next stage by the run condition and hence relative to $U$. Remove all such clauses from $U$ by the deletion lemma: what remains is $N_\infty$, and every member of $\mathrm{Red}(U)$ stays redundant.

## Depends on

- [The persistent limit of a run](persistent-limit-of-a-superposition-run.md)
- [Redundancy with respect to a clause set](redundancy-of-a-superposition-clause.md)

## Proof depends on

- [Deletion of redundant clauses preserves redundancy](deleting-redundant-clauses-preserves-redundancy.md)

## Sources

- U. Waldmann, [*Automated Reasoning II*](https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf), summer term 2024, §3.4, Lemmas 3.12–3.14, p. 60. The proof of Lemma 3.14 is left as an exercise; this argument is supplied here.
