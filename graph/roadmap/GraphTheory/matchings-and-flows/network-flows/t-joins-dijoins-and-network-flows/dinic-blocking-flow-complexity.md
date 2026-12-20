# Dinic's algorithm runs in $O(n^2 m)$ time

Let $N = (V, A, c, s, t)$ be a finite capacitated directed network with $n = |V| \ge 2$, $m = |A| \ge 1$, $s \ne t$, and nonnegative arc capacities $c : A \to \mathbb{R}_{\ge 0}$. Dinic's algorithm, which in each phase computes a blocking flow of the level network of the residual network and augments by it, uses at most $n - 1$ phases, each taking $O(n m)$ time, and so runs in $O(n^2 m)$ time.

## Proof idea

The Dinitz phase lemma bounds the number of phases by $n - 1$, since the residual distance from $s$ to $t$ grows in each phase and is at most $n - 1$ while $t$ is reachable. Within a phase, each arc is deleted from the level network at most once, and each augmenting path, of length at most $n$, saturates at least one arc, so with dead-end pointers a phase takes $O(n m)$ time.

## Depends on

- [Correctness of Dinitz's algorithm](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/blocking-flows-and-push-relabel/dinitz-algorithm-correctness.md)
- [Level networks and blocking flows](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/blocking-flows-and-push-relabel/level-networks-and-blocking-flows.md)

## Proof depends on

- [Dinitz phase lemma](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/blocking-flows-and-push-relabel/dinitz-phase-lemma.md)

## Sources

- E. A. Dinic, "Algorithm for solution of a problem of maximum flow in a network with power estimation", *Soviet Mathematics Doklady* 11 (1970), 1277–1280.
