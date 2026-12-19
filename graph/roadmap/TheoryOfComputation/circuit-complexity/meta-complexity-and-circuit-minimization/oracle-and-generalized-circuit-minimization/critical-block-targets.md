# Critical targets in the block construction

Let $n=2^b$ with $b\ge 1$, and partition $V=\{0,1\}^{3b}$ into $n$ blocks $V_i$ of size $n^2$. Let $\mathcal F$ consist of the $3b$ coordinate sets $\{v\in V:v_j=1\}$. For a target $A\subseteq V$, write $A_i=A\cap V_i$.

The target is *critical* if for each $i\in[n]$ it is impossible to construct $A$ in at most $n\log_2 n$ unions, intersections and complements starting from $\mathcal F$ and the pieces $A_j$ with $j\ne i$. The same coordinate sets remain available whichever piece is left out.

## Depends on

- [Discrete complexity of a set](discrete-complexity-of-a-set.md)

## Proof depends on

None.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, §3.2, p. 22:15, immediately before Lemma 9.
