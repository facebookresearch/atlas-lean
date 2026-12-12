# Set Cover Conjecture (SCC)

The Set Cover Conjecture of Cygan, Dell, Lokshtanov, Marx, Nederlof, Okamoto, Paturi, Saurabh and Wahlström asserts that exact Set Cover on an $n$-element universe cannot be solved substantially faster than $2^n$ time, even when every set in the family is small.

An instance of Set Cover consists of a finite universe $U$ with $|U| = n$, a family $\mathcal{F} = \{S_1, \dots, S_m\}$ of subsets of $U$ and an integer $t \ge 0$; the question is whether at most $t$ members of $\mathcal{F}$ have union $U$ (equivalently, some subfamily of size at most $t$ covers $U$, so $t \ge m$ asks only whether $\bigcup \mathcal{F} = U$). Running times are measured on a deterministic word-RAM with words of $O(\log(n + m))$ bits, as functions of $n$ and $m$.

**Conjecture (SCC).** For every real $\varepsilon > 0$ there is an integer $\Delta \ge 1$ such that no algorithm decides Set Cover on all instances with $|S_i| \le \Delta$ for every $i$ in time

$$O\left(2^{(1-\varepsilon)n} \cdot \mathrm{poly}(m)\right).$$

Here $\mathrm{poly}(m)$ is a fixed polynomial in $m$, and the bound must hold for all $n$, $m$ and all such instances. The quantifier order matters: $\Delta$ may grow as $\varepsilon \to 0$, and it must, since instances with $\Delta \le 2$ are minimum edge cover problems and are solvable in polynomial time. Because instances with bounded set size are a subclass, the conjecture implies the weaker statement that general Set Cover admits no $O((2-\delta)^n \cdot \mathrm{poly}(m))$-time algorithm for any $\delta > 0$. The randomized variant, which also excludes bounded-error randomized algorithms, is a stronger hypothesis.

## Depends on

- [The SET COVER decision problem](../../np-completeness/set-systems-and-location/set-cover/set-cover-dec.md)

## Proof depends on

None.

## What would settle it

A refutation is an $\varepsilon > 0$ together with, for every $\Delta$, an algorithm deciding $\Delta$-bounded Set Cover in time $O(2^{(1-\varepsilon)n} \cdot \mathrm{poly}(m))$. A proof would in particular show $\mathsf{P} \ne \mathsf{NP}$, so a realistic partial target is a conditional derivation of SCC from the Strong Exponential Time Hypothesis, which Cygan et al. leave open.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Dynamic programming over subsets of $U$, and the inclusion-exclusion method of Björklund, Husfeldt and Koivisto, solve Set Cover in time $2^n \cdot \mathrm{poly}(n, m)$. Cygan et al. show that SCC implies matching lower bounds for Steiner Tree, Set Partitioning and other problems, and they list the relation between SCC and the [Strong Exponential Time Hypothesis](../fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md) as open.

## Sources

- M. Cygan, H. Dell, D. Lokshtanov, D. Marx, J. Nederlof, Y. Okamoto, R. Paturi, S. Saurabh, M. Wahlström, "On problems as hard as CNF-SAT", *ACM Transactions on Algorithms* 12(3) (2016), [doi:10.1145/2925416](https://doi.org/10.1145/2925416); preprint arXiv:1112.2275v3. Statement of the Set Cover Conjecture and the open relation to SETH.
- A. Björklund, T. Husfeldt, M. Koivisto, "Set partitioning via inclusion-exclusion", *SIAM Journal on Computing* 39(2) (2009) 546-563, [doi:10.1137/070683933](https://doi.org/10.1137/070683933).
