# Reset multi-counter systems

A *reset multi-counter system* (rMCS) is a tuple $\mathcal M = (Q, C, \delta, Q_0)$ where:

- $Q$ is a finite set of *control states*;
- $C$ is a finite set of *counters*;
- $Q_0 \subseteq Q$ is the set of *initial states*; and
- $\delta \subseteq Q \times \mathit{OP} \times C \times Q$ is the *transition relation*, where $\mathit{OP} := \{\mathit{inc}, \mathit{dec}, \mathit{res}\}$.

As a naming convention of this page, $Q$, $C$ and $\mathit{OP}$ are taken pairwise disjoint so that states, operations and counters are distinct symbols.

A *run* of $\mathcal M$ is a finite or infinite sequence $\rho = \rho_0 \rho_1 \cdots \in Q_0 \times (\mathit{OP} \times C \times Q)^\infty$ (that is, $\rho_0 \in Q_0$, every consecutive four-element block $(\rho_{3k}, \rho_{3k+1}, \rho_{3k+2}, \rho_{3k+3})$ starting at a state position $3k$ with $3k + 3 < |\rho|$ belongs to $\delta$, and a finite run has length $3m + 1$ for some $m \in \mathbb N$, ending at a control state $\rho_{3m} \in Q$) such that counters remain non-negative: there exists an injection $f_\rho$ from the set of positions $i$ in $\rho$ with $(\rho_i, \rho_{i+1}) = (\mathit{dec}, c)$ (for some $c \in C$) into the set of positions of $\rho$, mapping each such position $i$ to a strictly earlier position $j < i$ such that $(\rho_j, \rho_{j+1}) = (\mathit{inc}, c)$ and $(\rho_k, \rho_{k+1}) \neq (\mathit{res}, c)$ for all $k$ with $j < k < i$.

If $Q_0 = \emptyset$, $\mathcal M$ has no runs. If $C = \emptyset$, then $\delta = \emptyset$ and every run of $\mathcal M$ is a single-element sequence $\rho_0 \in Q_0$ ($m = 0$).

A *multi-counter system* (MCS) is an rMCS whose transition relation contains no reset transitions ($\delta \subseteq Q \times \{\mathit{inc}, \mathit{dec}\} \times C \times Q$).

The *control-state reachability problem* for rMCS asks, given an rMCS $\mathcal M = (Q, C, \delta, Q_0)$ and a control state $q \in Q$, whether $\mathcal M$ has a finite run containing $q$. The *repeated control-state reachability problem* for rMCS asks, given $\mathcal M = (Q, C, \delta, Q_0)$ and $q \in Q$, whether $\mathcal M$ has an infinite run in which $\rho_{3k} = q$ for infinitely many $k \in \mathbb N$.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Decker, P. Habermehl, M. Leucker and D. Thoma, "Ordered Navigation on Multi-attributed Data Words", in *CONCUR 2014 - Concurrency Theory*, Lecture Notes in Computer Science 8704, Springer, 2014, pp. 497-511, doi:[10.1007/978-3-662-44584-6_34](https://doi.org/10.1007/978-3-662-44584-6_34) (not read; unverified); read as arXiv:1404.6064v1 (<https://arxiv.org/abs/1404.6064v1>, 25 pp.): Section 2 ("Multi-counter Systems", p. 5) and Section 5 (p. 12, control-state reachability and repeated control-state reachability in rMCS).
