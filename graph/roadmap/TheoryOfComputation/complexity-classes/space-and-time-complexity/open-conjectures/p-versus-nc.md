# The P versus NC question

Does every problem decidable in deterministic polynomial time admit a fast parallel algorithm? The question asks whether $\mathsf{P} = \mathsf{NC}$, that is, whether every polynomial-time language has log-space uniform Boolean circuits of polynomial size and polylogarithmic depth.

For $k \ge 1$, a language $L \subseteq \{0,1\}^*$ is in $\mathsf{NC}^k$ when there is a log-space uniform family $(C_n)_{n \ge 0}$ of Boolean circuits with gates $\wedge$, $\vee$ of fan-in at most $2$ and $\neg$, where $C_n$ has $n$ inputs, size at most $n^{c}$ for a constant $c$ and $n \ge 2$, depth $O(\log^k n)$, and $C_n(x) = 1$ exactly when $x \in L$, for every $x \in \{0,1\}^n$. Then $\mathsf{NC} = \bigcup_{k \ge 1} \mathsf{NC}^k$, and $\mathsf{NC} \subseteq \mathsf{P}$.

**Question.** Is $\mathsf{P} \subseteq \mathsf{NC}$, that is, $\mathsf{P} = \mathsf{NC}$? The conjecture is $\mathsf{NC} \subsetneq \mathsf{P}$.

The Circuit Value Problem is $\mathsf{P}$-complete under log-space many-one reductions (Ladner), and $\mathsf{NC}$ is closed under such reductions, so $\mathsf{P} = \mathsf{NC}$ holds if and only if the Circuit Value Problem is in $\mathsf{NC}$.

## Depends on

- [The complexity class P](../../the-classes-p-np-and-conp/p.md)
- [The class NC](../../time-and-space-complexity-classes/nc.md)
- [The class NC^k](../../time-and-space-complexity-classes/nck.md)

## Proof depends on

None.

## What would settle it

- An $\mathsf{NC}$ algorithm for the [Circuit Value Problem](../../../completeness-other-classes/circuit-value-problem/cvp-dec.md), or for any other $\mathsf{P}$-complete problem, would prove $\mathsf{P} = \mathsf{NC}$.
- A proof that some polynomial-time language has no log-space uniform circuits of polynomial size and depth $O(\log^k n)$ for any $k$ would prove $\mathsf{P} \ne \mathsf{NC}$. Since $\mathsf{L} \subseteq \mathsf{NC}^2$ (Borodin), this would also give $\mathsf{L} \ne \mathsf{P}$.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Known inclusions are $\mathsf{NC}^1 \subseteq \mathsf{L} \subseteq \mathsf{NL} \subseteq \mathsf{NC}^2 \subseteq \mathsf{NC} \subseteq \mathsf{P}$ (see [NC is contained in P](../../../circuit-complexity/parallel-complexity-class-nc/nc-subset-p.md)); none of $\mathsf{NC}^1 = \mathsf{P}$, $\mathsf{L} = \mathsf{P}$ or $\mathsf{NC} = \mathsf{P}$ is refuted. In a parallel random-access model without bit operations, Mulmuley proves that a $\mathsf{P}$-complete maximum-flow problem cannot be solved in polylogarithmic time with polynomially many processors, a separation that does not transfer to Boolean circuits.

## Sources

- S. A. Cook, "A taxonomy of problems with fast parallel algorithms", *Information and Control* 64(1–3) (1985), 2–22, https://doi.org/10.1016/S0019-9958(85)80041-3.
- R. E. Ladner, "The circuit value problem is log space complete for P", *ACM SIGACT News* 7(1) (1975), 18–20, https://doi.org/10.1145/990518.990519.
- W. L. Ruzzo, "On uniform circuit complexity", *Journal of Computer and System Sciences* 22(3) (1981), 365–383, https://doi.org/10.1016/0022-0000(81)90038-6.
- A. Borodin, "On relating time and space to size and depth", *SIAM Journal on Computing* 6(4) (1977), 733–744, https://doi.org/10.1137/0206054.
- K. Mulmuley, "Lower bounds in a parallel model without bit operations", *SIAM Journal on Computing* 28(4) (1999), 1460–1509, https://doi.org/10.1137/S0097539794282930.
- R. Greenlaw, H. J. Hoover and W. L. Ruzzo, *Limits to Parallel Computation: P-Completeness Theory*, Oxford University Press, 1995.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, https://doi.org/10.1017/CBO9780511804090.
