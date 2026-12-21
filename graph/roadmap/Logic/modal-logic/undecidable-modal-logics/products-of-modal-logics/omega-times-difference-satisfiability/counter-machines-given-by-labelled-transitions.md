# Counter machines given by labelled transitions

A *counter machine* is a tuple $\mathcal M = (Q, q_{\mathsf{init}}, n, \Delta, H)$ where

- the control states form a finite set $Q$, and $q_{\mathsf{init}} \in Q$ is the initial state;
- $n < \omega$ is the number of counters, which are numbered $0, \dots, n - 1$ (the case $n = 0$, with no counters, is included);
- $\Delta \subseteq Q \times \mathit{Op}_n \times Q$ is a set of labelled transitions, each labelled by an element of the set $\mathit{Op}_n$ of counter operations, which consists of $i^{++}$, $i^{--}$ and $i^{??}$ for each $i < n$: $i^{++}$ adds one to counter $i$, $i^{--}$ subtracts one from it, and $i^{??}$ tests whether it is zero;
- $H \subseteq Q$ is the set of halting states, which $\Delta$ determines: $q \in H$ exactly when there is no transition $(q, \alpha, q') \in \Delta$ with $\alpha \in \mathit{Op}_n$ and $q' \in Q$.

A *configuration* of $\mathcal M$ is a pair $(q, v)$ of a state $q \in Q$ and a function $v : \{0, \dots, n - 1\} \to \omega$, where $v(i)$ is the value held by counter $i$. The set of configurations of $\mathcal M$ is $\mathrm{Conf}_{\mathcal M}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.1, pp. 104–105, the definitions of a counter machine, of its halting states and of its configurations. The thesis credits counter machines to M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967 (its reference [87]).
