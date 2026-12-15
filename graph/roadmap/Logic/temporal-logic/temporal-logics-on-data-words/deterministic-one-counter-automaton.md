# Deterministic one-counter automata

A [one-counter automaton](one-counter-automaton.md) $\mathcal A=(Q,q_I,\delta,F)$ is deterministic when for every state $q\in Q$ one of the following holds: $\mathcal A$ has a unique transition from $q$ and it increments the counter; $\mathcal A$ has exactly two transitions from $q$, one with instruction $\mathtt{ifzero}$ and the other with instruction $\mathtt{dec}$; or $\mathcal A$ has no transition from $q$.

In the transition system induced by a deterministic one-counter automaton, each configuration has at most one successor. One-counter automata in full generality are understood as nondeterministic one-counter automata.

## Depends on

- [One-counter automata](one-counter-automaton.md)

## Sources

- S. Demri, R. Lazić and A. Sangnier, "Model checking memoryful linear-time logics over one-counter automata", *Theoretical Computer Science* 411(22–24), pp. 2298–2316, 2010, doi:[10.1016/j.tcs.2010.02.021](https://doi.org/10.1016/j.tcs.2010.02.021); read in arXiv:0810.5517v2 ([arXiv](https://arxiv.org/abs/0810.5517v2)), whose numbering is used: §2.1 (deterministic one-counter automata).
