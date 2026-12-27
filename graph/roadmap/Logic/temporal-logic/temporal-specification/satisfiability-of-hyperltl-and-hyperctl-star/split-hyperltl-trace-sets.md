# Split trace sets for HyperLTL

Fix a finite set $AP$ of propositions and a marker $m\notin AP$. Write $\mu=\{m\}$ for the marker letter, $\mu^b$ for $b$ copies of that letter, and $\mu^\omega$ for its infinite repetition. A nonempty trace set $T\subseteq(2^{AP\cup\{m\}})^\omega$ is split if there exist an integer $b\ge 0$ and a disjoint partition $T=T_1\sqcup T_2$ such that every trace in $T_1$ is $u\mu^\omega$ for a word $u$ of length $b$ over $2^{AP}$, and every trace in $T_2$ is $\mu^b t$ for a trace $t\in(2^{AP})^\omega$. Either part of the partition may be empty. The split point $b$ and the partition are unique. The left part is $T_\ell=T_1$, and the right part is $T_r=\{t\in(2^{AP})^\omega:\mu^b t\in T_2\}$.

## Depends on

- [HyperLTL](../hyperltl.md)

## Proof depends on

None.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", Logical Methods in Computer Science 21(1), 2025, article 3, doi:10.46298/lmcs-21(1:3)2025, arXiv:2303.16699v5, Section 4.2, definition immediately preceding Lemma 4.12, p. 3:16.
