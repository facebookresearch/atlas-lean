# The LCTRS of a binary Post correspondence instance is terminating

Let $N \ge 1$, let $P = ((\alpha_1, \beta_1), \ldots, (\alpha_N, \beta_N))$ be a list of $N$ dominoes over $\{0, 1\}$ with nonempty words and $\alpha_i \neq \beta_i$ for at least one $i \in \{1, \ldots, N\}$, and let $\mathcal R_P$ be [the LCTRS of $P$](lctrs-of-a-binary-pcp-instance.md). Then $\mathcal R_P$ is terminating in the sense of [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md): its rewrite relation $\to_{\mathcal R_P}$, rule steps and calculation steps together, admits no infinite chain $t_0 \to_{\mathcal R_P} t_1 \to_{\mathcal R_P} t_2 \to_{\mathcal R_P} \cdots$ of terms.

## Remarks

The source's claims beyond the statement above. In Section 4, Lemma 1 (p. 303) states that for any LCTRS $\mathcal R$, the transformed term rewriting system $\overline{\mathcal R}$ has the same rewrite relation as $\mathcal R$, and Example 3 (p. 305) describes $\overline{\mathcal R}_P$ and remarks that LPO or dependency pairs show this infinite TRS terminating.

## Depends on

- [The LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md)
- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)

## Proof depends on

- [Termination of an LCTRS by the recursive path ordering](recursive-path-ordering-for-lctrss/termination-of-lctrs-by-recursive-path-ordering.md)
- [The rules of the LCTRS of a binary Post correspondence instance are oriented by the recursive path ordering](rpo-orientation-of-the-pcp-lctrs.md)

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 3, proof of Theorem 1, p. 302; Section 4, Lemma 1, p. 303, and Example 3, p. 305; References, item [12], p. 315.
- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Section 6.2, Theorem 5, pp. 15–16, and Appendix A.3, pp. 23–27.
