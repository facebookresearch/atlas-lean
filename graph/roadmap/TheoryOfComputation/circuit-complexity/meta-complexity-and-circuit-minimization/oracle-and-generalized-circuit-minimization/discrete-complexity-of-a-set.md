# Discrete complexity of a set

Let $V$ be a finite set and let $\mathcal B=(B_1,\ldots,B_m)$ be a family of nonempty subsets of $V$. A construction starts with these sets. Each step appends the union or intersection of two earlier sets, or the complement in $V$ of one earlier set. Earlier sets may be used more than once.

For $A\subseteq V$, its *discrete complexity* $D(A\mid\mathcal B)$ is the least number of steps in a construction ending in $A$, when such a construction exists. Returning one of the generators costs zero steps. In particular, the test $D(A\mid\mathcal B)\le s$ asks whether a construction of length at most $s$ exists; it does not assign a finite cost to an unconstructible target.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, §1.1.1, p. 22:4, and §3.1, pp. 22:14–15.
