# Configuration words with a common upper bound are equal or successive

Let $M$ be a deterministic Turing machine whose states are partitioned into $Q_1, Q_2, Q_3$ with every transition from $Q_i$ leading to $Q_{i+1}$ (indices mod $3$), let $\mathcal C$ be the set of configuration words of $M$ over the base alphabet $A_{\mathrm{base}}$, and let $A = A_{\mathrm{base}} \cup A_{\mathrm{amb}}$ be ordered by $\le_A$, extended [letterwise to words of equal length](word-le.md). If $u_1, u_2 \in \mathcal C$ and some $v \in A^*$ has $u_1 \le_A v$ and $u_2 \le_A v$, then $u_1 = u_2$ or one of $u_1, u_2$ encodes the successor configuration of the other.

## Depends on

- [Word Le](word-le.md)

## Proof depends on

None.

## Expansion

- Define the base alphabet $A_{\mathrm{base}}$ of tape letters, letters marked by an incoming or outgoing transition, head letters $[q.a]$ and the separator $\#$ (Kuperberg, Section 6.3).
- Define configuration words of $M$, the words over $A_{\mathrm{base}}$ that encode a configuration with its incoming and outgoing transitions consistently (Kuperberg, Section 6.3).
- Define the alphabet $A_{\mathrm{amb}}$ of unordered pairs of base letters that can replace each other between two successive configurations of the same length (Kuperberg, Section 6.4).
- Define the order $\le_A$ on $A$, in which a base letter lies below each pair that contains it (Kuperberg, Section 6.4).

## Sources

- D. Kuperberg, "Positive First-order Logic on Words and Graphs", *Logical Methods in Computer Science* 19(3), 2023, paper 7, doi:10.46298/lmcs-19(3:7)2023; read as arXiv:2201.11619v5, <https://arxiv.org/abs/2201.11619v5>: Sections 6.2 to 6.5, Lemma 6.6 and its proof.
