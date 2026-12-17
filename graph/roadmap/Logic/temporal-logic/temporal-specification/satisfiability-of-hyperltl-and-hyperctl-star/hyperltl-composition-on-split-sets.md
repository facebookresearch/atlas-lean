# HyperLTL combines specifications on the two parts of a split trace set

Fix a finite set $AP$ of propositions and a marker $m\notin AP$. From any HyperLTL sentence $\varphi_\ell$ over $AP\cup\{m\}$ and any HyperLTL sentence $\varphi_r$ over $AP$, one can effectively construct a HyperLTL sentence $\psi$ over $AP\cup\{m\}$ such that for every split trace set $T\subseteq(2^{AP\cup\{m\}})^\omega$, the sentence $\psi$ holds on $T$ if and only if $\varphi_\ell$ holds on its left part $T_\ell$ and $\varphi_r$ holds on its right part $T_r$.

## Depends on

- [HyperLTL](../hyperltl.md)
- [Split trace sets for HyperLTL](split-hyperltl-trace-sets.md)

## Proof depends on

None.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", Logical Methods in Computer Science 21(1), 2025, article 3, doi:10.46298/lmcs-21(1:3)2025, arXiv:2303.16699v5, Section 4.2, Lemma 4.12, p. 3:16.
