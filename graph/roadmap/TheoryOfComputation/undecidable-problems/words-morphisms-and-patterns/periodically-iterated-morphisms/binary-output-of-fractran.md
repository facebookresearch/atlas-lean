# The binary output of a Fractran program

Let $2=N_0,N_1,\ldots$ be the finite or infinite run of a Fractran program $F$ on input $2$. Its output word $W_F$ is obtained by reading the successive values $N_1,N_2,\ldots$ in order. A value divisible by $3$ emits the letter $0$; a value divisible by $5$ but not by $3$ emits $1$; all other values emit nothing. In particular, a value divisible by both primes emits only $0$.

The output may be empty, finite or infinite. It is infinite precisely when the run is infinite and infinitely many of its values are divisible by $3$ or $5$.

## Depends on

- [Fractran programs](../../../computability/generalized-collatz-problem/fractran-programs.md)

## Proof depends on

None.

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), Definition 2.5 and the paragraph following it.
