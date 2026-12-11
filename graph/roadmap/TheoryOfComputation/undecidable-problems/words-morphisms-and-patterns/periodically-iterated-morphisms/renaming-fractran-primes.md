# Renaming the primes of a Fractran program

Let $p_1,\ldots,p_t$ be all distinct primes used by a Fractran program $F$. Choose distinct primes $q_1,\ldots,q_t$, and form $G$ by simultaneously substituting $q_j$ for $p_j$ in each fraction. For a prime $p$ and a positive integer $m$, write $v_p(m)$ for the exponent of $p$ in $m$.

Suppose $M,N$ are positive starting integers with $v_{p_j}(M)=v_{q_j}(N)$ for every $j$. The runs of $F$ on $M$ and of $G$ on $N$ have the same length (possibly infinite). At each step $i$ for which their values exist, the corresponding register exponents still agree:

$$
v_{p_j}(F^i(M))=v_{q_j}(G^i(N))\qquad (1\le j\le t).
$$

## Depends on

- [Fractran programs](../../../computability/generalized-collatz-problem/fractran-programs.md)

## Proof depends on

None.

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), Remark 2.4 and its halting-preserving use in the proof of Theorem 4.15.
