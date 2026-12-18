# Ogihara–Watanabe: no sparse btt-hard sets for NP unless P = NP

Ogihara and Watanabe extended Mahaney's theorem to bounded truth-table reductions: no sparse set is NP-hard under such reductions unless P equals NP.

**Theorem (Ogihara–Watanabe, 1991).** If there is a sparse set $S$ (with $|S \cap \{0,1\}^{n}| \le p(n)$ for a polynomial $p$) such that every language in $\mathrm{NP}$ is reducible to $S$ by a polynomial-time bounded truth-table reduction (a reduction making at most a constant number $k$ of nonadaptive queries and combining the answers by a fixed Boolean function), then $\mathrm{P} = \mathrm{NP}$.

## Expansion

Ogihara and Watanabe work with the left set of $\mathrm{SAT}$, the set of pairs $(\varphi, a)$ such that $\varphi$ has a satisfying assignment lexicographically at least $a$, which is $\mathrm{NP}$-complete and has a useful monotone structure. A bounded truth-table reduction of this left set to a sparse set, together with self-reducibility, lets a deterministic algorithm prune the search tree of partial assignments to polynomially many nodes per level, because the sparse set has few possible answer patterns.

Key unstated prerequisites needed before this node is ready for formalization:

- The left set of $\mathrm{SAT}$ and its self-reducibility.
- Bounded truth-table reductions and counting their query-answer patterns against a sparse oracle.

## Depends on

- [Mahaney's theorem: sparse NP-complete sets imply P = NP](../../complexity-classes/mahaney-s-theorem/mahaney.md)

## Proof depends on

- [Mahaney's theorem: sparse NP-complete sets imply P = NP](../../complexity-classes/mahaney-s-theorem/mahaney.md)

## Sources

- M. Ogiwara and O. Watanabe, "On polynomial-time bounded truth-table reducibility of NP sets to sparse sets", SIAM Journal on Computing 20(3) (1991), 471–483, [doi:10.1137/0220030](https://doi.org/10.1137/0220030) (main theorem, stated in the abstract and Section 1).
