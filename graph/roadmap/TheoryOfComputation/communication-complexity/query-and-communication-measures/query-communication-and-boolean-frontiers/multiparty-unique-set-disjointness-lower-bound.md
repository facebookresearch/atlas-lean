# Tight multiparty unique set-disjointness bound

Let $\varepsilon_0 = \frac{3}{10} \bigl(1 - \sqrt{\frac{1}{2} \log_2 \frac{4}{3}}\bigr)$ (about $0.163$). For every constant $\varepsilon$ with $0 \le \varepsilon < \varepsilon_0$ there is a constant $c(\varepsilon) > 0$ such that for all $n \ge 1$ and $k \ge 2$, the [$\varepsilon$-error randomized communication complexity](number-in-hand-blackboard-protocols.md) of [$k$-party set disjointness with the unique intersection promise](multiparty-set-disjointness-with-the-unique-intersection-promise.md) in the number-in-hand blackboard model satisfies

$$R_\varepsilon(\mathrm{UDISJ}_{n,k}) \ge c(\varepsilon) \cdot \frac{n}{k},$$

that is, $R_\varepsilon(\mathrm{UDISJ}_{n,k}) = \Omega(n/k)$.

## Remarks

The source's claims beyond the statement above. Gronemeier writes: "By the upper bound shown in [4] this result is asymptotically optimal with respect to the number of players k and the size of the inputs n." and "Up to now the best known lower bound was Ω(n/(k log k)) by Chakrabarti, Khot, and Sun [4], who also proved an asymptotically optimal lower bound for one-way protocols." (Section 1.1), where [4] is A. Chakrabarti, S. Khot and X. Sun, "Near-optimal lower bounds on the multi-party communication complexity of set disjointness", *Proceedings of the 18th IEEE Conference on Computational Complexity*, 2003, pp. 107–117.

## Depends on

- [Number-in-hand blackboard protocols](number-in-hand-blackboard-protocols.md)
- [Multiparty set disjointness with the unique intersection promise](multiparty-set-disjointness-with-the-unique-intersection-promise.md)

## Proof depends on

- [Conditional information complexity lower-bounds multiparty communication](conditional-information-complexity-lower-bounds-multiparty-communication.md)
- [Direct-sum theorem for multiparty conditional information complexity](direct-sum-theorem-for-multiparty-conditional-information-complexity.md)
- [Conditional information complexity of the $k$-party AND](conditional-information-complexity-of-multiparty-and.md)

## Background

- [BJKS information-complexity direct-sum lower bound for disjointness](bjks-information-complexity-disjointness.md): the two-party direct-sum argument for disjointness.

## Sources

- A. Gronemeier, "Asymptotically optimal lower bounds on the NIH-multi-party information complexity of the AND-function and disjointness", *Proceedings of STACS 2009*, LIPIcs 3, pp. 505–516, 2009, <https://doi.org/10.4230/LIPIcs.STACS.2009.1846>: Theorem 1.2, with the range of $\varepsilon$ from Theorem 3.2, derived in Sections 2.4 and 3 from Theorem 3.2 through Observation 2.9 (the problem is an $\mathrm{OR}_n$-$\mathrm{AND}_k$-direct sum), the remark opening Section 3 that the distribution of Definition 3.1 is collapsing for $\mathrm{OR}_n$ and $\mathrm{AND}_k$, is partitioned by $D$ and honors the unique intersection promise, Theorem 2.8 and Theorem 2.4.
