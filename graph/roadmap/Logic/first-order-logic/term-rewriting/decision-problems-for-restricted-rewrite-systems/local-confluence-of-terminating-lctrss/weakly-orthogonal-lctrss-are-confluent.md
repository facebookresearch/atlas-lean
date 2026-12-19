# Weakly orthogonal LCTRSs are confluent

Every [weakly orthogonal LCTRS](weakly-orthogonal-lctrs.md) $\mathcal R$ is [confluent](../../confluence-of-a-relation.md): for all terms $s$, $t$ and $u$ with $t \leftarrow_{\mathcal R}^* s \to_{\mathcal R}^* u$, there exists a term $v$ such that $t \to_{\mathcal R}^* v \leftarrow_{\mathcal R}^* u$.

## Remarks

Kop and Nishida state this as Theorem 4 (authors' copy, Section 6.1, p. 15) and deduce it in Appendix A.3 (pp. 22–23) from the diamond property of parallel rewriting together with the inclusions ${\to_{\mathcal R}} \subseteq {\Rightarrow_{\mathcal R}} \subseteq {\to_{\mathcal R}^*}$. Schöpf and Middeldorp restate it as Theorem 1 for weak orthogonality defined with $\mathrm{CCP}(\mathcal R)$ (CADE 2023, Section 3, p. 479).

## Depends on

- [Weakly orthogonal LCTRS](weakly-orthogonal-lctrs.md)
- [Confluence of a relation](../../confluence-of-a-relation.md)

## Proof depends on

- [Parallel rewriting for an LCTRS](parallel-rewriting-for-lctrs.md)

## Expansion

The confluence proof via [Parallel rewriting for an LCTRS](parallel-rewriting-for-lctrs.md) uses the diamond property of parallel rewriting $\Rightarrow_{\mathcal R}$ together with the inclusions ${\to_{\mathcal R}} \subseteq {\Rightarrow_{\mathcal R}} \subseteq {\to_{\mathcal R}^*}$. Kop and Nishida prove the diamond property (authors' copy, Appendix A.3, Lemmas 4 and 5 and proof of Theorem 4, pp. 21–23, using [most general unifiers](../../../first-order-unification/is-mgu.md)) for weak orthogonality in their Definitions 1 and 2 (Section 6.1, pp. 14–15), where critical pairs omit the extra-variable equations $\psi$, exclude overlaps between two calculation rules, and check triviality for every substitution respecting $s\ [\varphi]$. That notion differs from the CADE 2023 / IJCAR 2024 notion on [Weakly orthogonal LCTRS](weakly-orthogonal-lctrs.md) (CADE 2023, Section 3, Definitions 2 and 4, pp. 477 and 479), for which Schöpf and Middeldorp state confluence (Theorem 1, p. 479) without proving the diamond property. A good expansion closes this gap: either introduce Kop and Nishida's notion of weak orthogonality, state the diamond property for it (settled by Appendix A.3, pp. 21–23), and relate the two notions, or provide a settled source proving the diamond property directly for CADE 2023 weak orthogonality.

## Sources

- J. Schöpf and A. Middeldorp, "Confluence Criteria for Logically Constrained Rewrite Systems", in B. Pientka and C. Tinelli (eds.), *Automated Deduction – CADE 29*, Lecture Notes in Artificial Intelligence 14132, Springer, 2023, pp. 474–490, [doi:10.1007/978-3-031-38499-8_27](https://doi.org/10.1007/978-3-031-38499-8_27); read in the publisher's open-access PDF, whose page numbers are used: Section 3, Definitions 2 and 4 and Theorem 1, pp. 477 and 479.
- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Section 6.1, Definitions 1 and 2 and Theorem 4, pp. 14–15, and Appendix A.3, pp. 21–23.
