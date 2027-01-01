# Two-counter machines with zero tests and their acceptance

A two-counter machine moves between finitely many states by incrementing, decrementing or testing for zero one of two counters, and it accepts if from zero counters it can reach a final state with both counters zero.

A *two-counter machine* (2CM) $\mathcal M = (Q, q_0, Q_f, T)$ has finitely many states $Q$, among them an initial state $q_0$ and the final states forming a set $Q_f$, and finitely many transitions in $T$. Each transition leads from a state $q$ to a state $q'$ and is either an instruction $(q, f, q')$, where $f$ is $\mathrm{inc}(i)$ or $\mathrm{dec}(i)$ for a counter $i \in \{1, 2\}$, or a zero test $(q, 0(i), q')$ for a counter $i \in \{1, 2\}$. Configurations are triples $(q, k_1, k_2) \in Q \times \mathbb N \times \mathbb N$. A transition from state $q$ to state $q'$ changes the configuration $(q, k_1, k_2)$ into one with state $q'$ as follows:

- $(q, \mathrm{inc}(i), q')$ adds $1$ to $k_i$;
- $(q, \mathrm{dec}(i), q')$ applies only if $k_i > 0$, and subtracts $1$ from $k_i$;
- $(q, 0(i), q')$ applies only if $k_i = 0$, and changes no counter;

in each case the other counter stays the same. Write $\Rightarrow_{\mathcal M}$ for the union of these one-step relations and $\Rightarrow_{\mathcal M}^*$ for its reflexive and transitive closure. The machine $\mathcal M$ *accepts* if from $(q_0, 0, 0)$ it can reach, in finitely many steps, a configuration $(q_f, 0, 0)$ with $q_f \in Q_f$. A machine is *given by finite data* when $Q$, $q_0$, $Q_f$ and the transitions of $T$ are listed.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Herrmann and J. Osterholzer, "Non-Global Parikh Tree Automata", in *Proceedings of the 14th International Workshop on Non-Classical Models of Automata and Applications (NCMA 2024)*, Electronic Proceedings in Theoretical Computer Science 407, 2024, pp. 100–117, doi:[10.4204/EPTCS.407.8](https://doi.org/10.4204/EPTCS.407.8); read as arXiv:2409.06973v1, whose numbering and pages are used here: Section 6, the definition of two-counter machines, their steps and acceptance (p. 113).
