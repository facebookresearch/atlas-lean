# Configuration words with a common upper bound are equal or successive

Let $M$ be a deterministic Turing machine whose states are partitioned into $Q_1, Q_2, Q_3$ with every transition from $Q_i$ leading to $Q_{i+1}$ (indices mod $3$), let $\mathcal C$ be the set of configuration words of $M$ over the base alphabet $A_{\mathrm{base}}$, and let $A = A_{\mathrm{base}} \cup A_{\mathrm{amb}}$ be ordered by $\le_A$, extended [letterwise to words of equal length](word-le.md). If $u_1, u_2 \in \mathcal C$ and some $v \in A^*$ has $u_1 \le_A v$ and $u_2 \le_A v$, then $u_1 = u_2$ or one of $u_1, u_2$ encodes the successor configuration of the other.

## Depends on

- [Word Le](word-le.md)

## Proof depends on

None.

## Expansion

- Define the base alphabet as $A_{\mathrm{base}}=\Gamma\cup(\Delta\times\Gamma)\cup(\Gamma\times\Delta)\cup(\Delta\times\Gamma\times\Delta)\cup(Q\times\Gamma)\cup\{\#\}$ for the tape alphabet $\Gamma$, transitions $\Delta$ and states $Q$ of $M$: the letters $a_\delta \in \Delta\times\Gamma$, $a^{\delta'} \in \Gamma\times\Delta$ and $a_\delta^{\delta'} \in \Delta\times\Gamma\times\Delta$ mark a tape cell the head just left by $\delta$, is about to enter by $\delta'$, or both, $[q.a]$ marks the head in state $q$ reading $a$, and $\#$ separates configurations (Kuperberg, 2023, arXiv:2201.11619v5, Section 6.3).
- Define a configuration word of $M$ as a word over $A_{\mathrm{base}}$ with no $\#$, exactly one letter of $Q\times\Gamma$, and either one letter $a_\delta$ and one letter $b^{\delta'}$ on the two sides of it or one letter $a_\delta^{\delta'}$ adjacent to it, with $\delta$ and $\delta'$ coherent with the tape content (Kuperberg, 2023, arXiv:2201.11619v5, Section 6.3).
- Define $A_{\mathrm{amb}}$ as the set of unordered pairs of distinct base letters $\{a,b\}$ such that $a$ can be replaced by $b$ in the encodings of two successive configurations of $M$ of the same length, namely, writing a transition as $(p,a,q,b,d)$ (in state $p$ reading $a$, go to state $q$, write $b$ and move in direction $d$), with $\_$ for an arbitrary entry and $-d$ for the direction opposite to $d$: the pairs $\{a_\delta,a\}$ and $\{a,a^{\delta'}\}$ for $a\in\Gamma$ and $\delta,\delta'\in\Delta$; $\{a^{\delta'},[q.a]\}$ for $\delta'=(\_,\_,q,\_,\_)$; $\{a_\delta^{\delta'},[q.a]\}$ for $\delta=(\_,\_,p,a,d)$ and $\delta'=(p,\_,q,\_,-d)$; $\{[p.a],b_\delta\}$ for $\delta=(p,a,\_,b,\_)$; and $\{[p.a],b_\delta^{\delta'}\}$ for $\delta=(p,a,q,b,d)$ and $\delta'=(q,\_,\_,\_,-d)$ (Kuperberg, 2023, arXiv:2201.11619v5, Section 6.4).
- Define the order $\le_A$ on $A=A_{\mathrm{base}}\cup A_{\mathrm{amb}}$ as the reflexive closure of the relation $a<_Ab$ for $a\in A_{\mathrm{base}}$, $b\in A_{\mathrm{amb}}$ and $a\in b$ (Kuperberg, 2023, arXiv:2201.11619v5, Section 6.4).

## Sources

- D. Kuperberg, "Positive First-order Logic on Words and Graphs", *Logical Methods in Computer Science* 19(3), 2023, paper 7, doi:10.46298/lmcs-19(3:7)2023; read as arXiv:2201.11619v5, <https://arxiv.org/abs/2201.11619v5>: Sections 6.2 to 6.5, Lemma 6.6 and its proof.
- arXiv:2201.11619v5 (2023), read; published as D. Kuperberg, *Positive first-order logic on words and graphs*, Logical Methods in Computer Science 19(3) (2023), paper 7. The step locators follow the arXiv version.
