# Parallel rewriting of a weakly orthogonal LCTRS has the diamond property

Let $\mathcal R$ be a [weakly orthogonal LCTRS](weakly-orthogonal-lctrs.md), and let $\Rightarrow_{\mathcal R}$ be its [parallel rewrite relation](parallel-rewriting-for-lctrs.md). For all terms $s$, $t$ and $q$, if $s \Rightarrow_{\mathcal R} t$ and $s \Rightarrow_{\mathcal R} q$, then there exists a term $w$ such that $t \Rightarrow_{\mathcal R} w$ and $q \Rightarrow_{\mathcal R} w$.

## Remarks

Kop and Nishida prove this property by induction on $s$ inside the proof of their Theorem 4, analyzing a root step against a parallel step according to the number of contracted positions that lie at non-variable positions of the root rule's left-hand side (authors' copy, Appendix A.3, pp. 22–23).

## Depends on

- [Weakly orthogonal LCTRS](weakly-orthogonal-lctrs.md)
- [Parallel rewriting for an LCTRS](parallel-rewriting-for-lctrs.md)

## Proof depends on

- [Unification of ranked terms through the curried encoding](../../../first-order-unification/unification-of-ranked-terms-through-the-curried-encoding.md)

## Expansion

Kop and Nishida prove the diamond property (authors' copy, Appendix A.3, pp. 22–23) for weak orthogonality in their Definition 2 (Section 6.1, p. 15): critical pairs without the extra-variable equations $\psi$ and triviality for every substitution respecting $s\ [\varphi]$. That notion is stricter than the CADE 2023 / IJCAR 2024 notion on [Weakly orthogonal LCTRS](weakly-orthogonal-lctrs.md). A good expansion either adds Kop and Nishida's notion of weak orthogonality or shows that their Lemmas 4 and 5 (authors' copy, Appendix A.3, pp. 21–22) hold for the constrained critical pairs of CADE 2023 Definition 2 (p. 477).

## Sources

- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Appendix A.3, proof of Theorem 4, pp. 21–23.
- J. Schöpf and A. Middeldorp, "Confluence Criteria for Logically Constrained Rewrite Systems", in B. Pientka and C. Tinelli (eds.), *Automated Deduction – CADE 29*, Lecture Notes in Artificial Intelligence 14132, Springer, 2023, pp. 474–490, [doi:10.1007/978-3-031-38499-8_27](https://doi.org/10.1007/978-3-031-38499-8_27); read in the publisher's open-access PDF, whose page numbers are used: Section 3, Definitions 2 and 4 and Theorem 1, pp. 477 and 479, and Section 4, Definition 7, p. 483.
