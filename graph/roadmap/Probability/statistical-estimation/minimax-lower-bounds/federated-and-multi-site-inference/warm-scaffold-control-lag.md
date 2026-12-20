# Control lag in warm-started SCAFFOLD

Consider a warm-started SCAFFOLD run with $M\ge 1$ clients, $T\ge 1$ rounds and $K\ge 1$ local steps per participating client per round, with models in $\mathbb R^d$ for an integer $d\ge 1$. Let $x^0$ be the initial global model and $x^t$ the global model after round $t$. For $1\le t\le T$, let $A_t\subseteq\{1,\ldots,M\}$ be the participating clients and, for $i\in A_t$, let $y_{i,k-1}^t$ be the local model immediately before step $k$, with $y_{i,0}^t=x^{t-1}$. For $1\le i\le M$ and $1\le k\le K$, initialize the stored location $a_{i,k}^0=x^0$. In round $t$, set $a_{i,k}^t=y_{i,k-1}^t$ if $i\in A_t$, and retain $a_{i,k}^t=a_{i,k}^{t-1}$ otherwise. The control lag at $0\le t\le T$ is

$$
L_t=\frac{1}{KM}\sum_{i=1}^M\sum_{k=1}^K\mathbb E\|a_{i,k}^t-x^t\|_2^2.
$$

The expectation is over the run's randomness, and $\|\cdot\|_2$ is the Euclidean norm.

## Depends on

- [SCAFFOLD control-variate federated optimization algorithm](scaffold-control-variate-algorithm.md)

## Proof depends on

None.

## Sources

- M. Noble, A. Bellet, and A. Dieuleveut, "Differentially Private Federated Learning on Heterogeneous Data," AISTATS (2022), PMLR 151, https://proceedings.mlr.press/v151/noble22a.html, Appendix C.3, stored gradient locations and control-lag definition.
