# Minsky's prime-exponent simulation of k-counter machines by two-counter machines

Any $k$-counter machine ($k \ge 1$) is simulated by a $2$-counter machine storing the Gödel product $N = p_1^{c_1} p_2^{c_2} \cdots p_k^{c_k}$ in counter $1$ and using counter $2$ as scratch for prime multiplication and exact divisibility tests.

Let $k \ge 1$ be an integer and let $p_1 < p_2 < \dots < p_k$ be the first $k$ prime numbers. Let $M$ be any $k$-counter machine with register values $(c_1, \dots, c_k) \in \mathbb{N}^k$ and instructions $\mathrm{INC}(r)$ and $\mathrm{JZDEC}(r, q)$ ($1 \le r \le k$).

**Theorem (Minsky).** There exists a $2$-counter machine $M_2$ over counters $(R_1, R_2)$ such that starting from initial configuration $(p_1^{c_1} \cdots p_k^{c_k}, 0)$, $M_2$ simulates $M$ step-by-step on $(c_1, \dots, c_k)$ and halts with $(p_1^{c'_1} \cdots p_k^{c'_k}, 0)$ if and only if $M$ halts with $(c'_1, \dots, c'_k)$:

- $\mathrm{INC}(r)$ is simulated by multiplying $R_1$ by $p_r$: repeatedly decrement $R_1$ by $1$ and increment $R_2$ by $p_r$ until $R_1 = 0$, then copy $R_2$ back into $R_1$;
- $\mathrm{JZDEC}(r, q)$ is simulated by testing divisibility of $R_1$ by $p_r$: repeatedly decrement $R_1$ in cycles of $p_r$ while incrementing $R_2$ by $1$ per complete cycle. If $R_1$ reaches $0$ cleanly at the end of a cycle (remainder $0$), $p_r \mid R_1$ (so $c_r > 0$), and copying $R_2 = R_1 / p_r$ back into $R_1$ completes the decrement; if $R_1$ reaches $0$ with nonzero remainder $t \in \{1, \dots, p_r - 1\}$, then $p_r \nmid R_1$ (so $c_r = 0$), and restoring $R_1 := p_r \cdot R_2 + t$ before jumping to label $q$ preserves $R_1$ unchanged.

Together with [Simulation of single-tape Turing machines by three-counter and four-counter machines](minsky-four-counter-tm-simulation.md), this is the counter-reduction step used by [Every partial recursive function is computed by a two-counter program](../../../equivalence-of-models/counter-machines/partial-recursive-functions-are-computed-by-two-counter-programs.md).

**Proof.** Unique prime factorization in $\mathbb{N}_{\ge 1}$ guarantees that $p_r \mid N \iff c_r \ge 1$, that $N \cdot p_r$ increments $c_r$ by $1$ while leaving all other exponents $c_j$ ($j \ne r$) unchanged, and that $N / p_r$ decrements $c_r$ by $1$ when $p_r \mid N$ while leaving all other exponents unchanged. The remainder-restoration loop recovers $p_r \cdot q + t = N$ identically when $p_r \nmid N$. Induction on the computation length of $M$ establishes exact simulation.

## Depends on

- [One step of a counter machine](../../../equivalence-of-models/counter-machines/counter-step.md)
- [Simulation of single-tape Turing machines by three-counter and four-counter machines](minsky-four-counter-tm-simulation.md)
- [Every partial recursive function is URM-computable](../../../equivalence-of-models/partrec-to-urm.md)

## Proof depends on

- [Simulation of single-tape Turing machines by three-counter and four-counter machines](minsky-four-counter-tm-simulation.md)
- [A URM-computable partial function is partial recursive](../../../equivalence-of-models/unlimited-register-machines/partrec-of-computable.md)

## Sources

- M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of Mathematics* 74(3):437–455, 1961, [doi:10.2307/1970290](https://doi.org/10.2307/1970290) (Theorem Ia: prime-exponent simulation of arbitrary counter machines by two-counter machines).
- M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, Englewood Cliffs, NJ, 1967 (Chapter 14, Theorem 14.1-1: universality of two-counter machines via $2^a 3^b 5^c$ encoding).
