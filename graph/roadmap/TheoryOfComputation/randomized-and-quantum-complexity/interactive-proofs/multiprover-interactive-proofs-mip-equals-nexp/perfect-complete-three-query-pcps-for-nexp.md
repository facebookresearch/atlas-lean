# Perfect-complete three-query PCPs for $\mathrm{NEXP}$

There is a constant $0<s<1$ such that every language $L\in\mathrm{NEXP}$ has a polynomial-time nonadaptive three-query PCP verifier over the binary alphabet $\{0,1\}$ with perfect completeness and soundness at most $s$.

On an input $x$ of length $n$, the verifier uses $\mathrm{poly}(n)$ random bits to choose three positions of a binary proof of length at most $2^{\mathrm{poly}(n)}$. Each position is written in $\mathrm{poly}(n)$ bits, and the verifier decides in polynomial time from $x$, its random string and the three proof bits it reads. The query positions do not depend on the bits read. Explicitly:

- if $x\in L$, some proof string is accepted with probability $1$;
- if $x\notin L$, every proof string is accepted with probability at most $s$.

Thus this uses the standard probabilistically checkable-proof model, with its usual completeness and soundness thresholds replaced by $1$ and $s$. The verifier accepts at most three of the eight possible answer triples at each random choice, so the system has free-bit complexity $\log_2 3$.

## Expansion

Make the local scaling argument in the proof of Ito–Kobayashi–Matsumoto Theorem 9(i) explicit: scale the constant-gap result for $1$-in-$3$ SAT to its succinct $\mathrm{NEXP}$ version, and record the resulting verifier's randomness and query bounds.

## Depends on

- [One-round oracularization of a three-query PCP](one-round-oracularization-of-three-query-pcp.md)
- [Probabilistically checkable proofs](../../../complexity-classes/time-and-space-complexity-classes/pcp.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Sources

- T. Ito, H. Kobayashi, and K. Matsumoto, “Oracularization and Two-Prover One-Round Interactive Proofs against Nonlocal Strategies”, *Proceedings of the 24th Annual IEEE Conference on Computational Complexity*, pp. 217–228, 2009, Theorem 9(i) and its proof, [https://doi.org/10.1109/CCC.2009.22](https://doi.org/10.1109/CCC.2009.22).
