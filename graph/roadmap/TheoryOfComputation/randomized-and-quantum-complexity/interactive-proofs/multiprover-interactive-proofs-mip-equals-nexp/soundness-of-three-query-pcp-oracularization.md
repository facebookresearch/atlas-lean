# Soundness of three-query PCP oracularization

Let $G$ be a nonadaptive three-query PCP game with value $w(G)$, and let $G'$ be its one-round oracularization. Then its classical two-prover value satisfies

$$
w(G)\le \operatorname{val}(G')\le 1-\frac{1-w(G)}{3}.
$$

Consequently, there is a constant $s'<1$ such that every language in $\mathrm{NEXP}$ has a two-prover one-round interactive proof system with perfect completeness and soundness at most $s'$.

## Proof sketch

For the lower bound, both provers answer consistently from a PCP proof attaining $w(G)$. For the upper bound, the second prover's deterministic strategy defines a PCP proof $\Pi$. On any question triple for which the first prover passes the simulation test while $\Pi$ fails the PCP predicate, the first prover's answer differs from $\Pi$ in at least one of the three positions, so the consistency test rejects with probability at least $1/3$. Since $\Pi$ passes the PCP predicate with probability at most $w(G)$, the oracularized game rejects with probability at least $(1-w(G))/3$.

Ito, Kobayashi and Matsumoto also give a constant $s<1$ for which every language in $\mathrm{NEXP}$ has a nonadaptive three-query PCP with perfect completeness and soundness at most $s$. Applying the displayed bound gives $s'=1-(1-s)/3<1$.

## Depends on

- [One-round oracularization of a three-query PCP](one-round-oracularization-of-three-query-pcp.md)
- [Promise class PCP(r, q)](../../../pcp-and-inapproximability/pcp-verifiers-and-local-tests/promise-class-pcp.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [One-round oracularization of a three-query PCP](one-round-oracularization-of-three-query-pcp.md)
- [Promise class PCP(r, q)](../../../pcp-and-inapproximability/pcp-verifiers-and-local-tests/promise-class-pcp.md)

## Sources

- T. Ito, H. Kobayashi, and K. Matsumoto, “Oracularization and Two-Prover One-Round Interactive Proofs against Nonlocal Strategies”, *Proceedings of the 24th Annual IEEE Conference on Computational Complexity*, pp. 217–228, 2009, Theorem 5 and Theorem 9(i), [https://doi.org/10.1109/CCC.2009.22](https://doi.org/10.1109/CCC.2009.22).
