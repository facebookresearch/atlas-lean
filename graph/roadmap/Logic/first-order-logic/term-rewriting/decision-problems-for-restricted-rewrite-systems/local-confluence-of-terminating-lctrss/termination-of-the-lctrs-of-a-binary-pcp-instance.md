# The LCTRS of a binary Post correspondence instance is terminating

Let $P = ((\alpha_1, \beta_1), \ldots, (\alpha_N, \beta_N))$ be a list of dominoes over $\{0, 1\}$ with nonempty words and $\alpha_i \neq \beta_i$ for at least one $i$, and let $\mathcal R_P$ be [the LCTRS of $P$](lctrs-of-a-binary-pcp-instance.md). Then $\mathcal R_P$ is terminating in the sense of [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md): its rewrite relation $\to_{\mathcal R_P}$, rule steps and calculation steps together, admits no infinite chain $t_0 \to_{\mathcal R_P} t_1 \to_{\mathcal R_P} t_2 \to_{\mathcal R_P} \cdots$ of terms.

## Remarks

The source states: "The LCTRS $\mathcal R_P$ is terminating by the recursive path order [12] with the precedence $\mathsf{start} > \mathsf{test} > \mathsf{alpha} > \mathsf{beta} > \mathsf 1 > \mathsf 0 > \mathsf e > \top > \bot$ and the well-founded order $\sqsupset_{\mathsf{Int}}$ on integers where $x \sqsupset_{\mathsf{Int}} y$ if and only if $x > y$ and $x \geqslant 0$. The key observation is that the constraint $[N \cdot m + i = n \wedge n > 0]$ in the recursive rules for $\mathsf{alpha}$ and $\mathsf{beta}$ ensure $n > m$ since $N > 0$ and $i \geqslant 1$." (p. 302), with the reference "Kop, C., Nishida, N.: Term rewriting with logical constraints. In: Fontaine, P., Ringeissen, C., Schmidt, R.A. (eds.) FroCoS 2013. LNCS (LNAI), vol. 8152, pp. 343–358." (p. 315). Its Example 3 adds: "For the LCTRS $\mathcal R_P$ in the proof of Theorem 1 the TRS $\overline{\mathcal R}_P$ consists of all unconstrained rules of $\mathcal R_P$ together with $f(v_1, \ldots, v_n) \to [\![ f(v_1, \ldots, v_n) ]\!]$ for all $f \in \mathcal F_{\mathsf{th}} \setminus \mathcal{V}\mathsf{al}$ and $v_1, \ldots, v_n \in \mathcal{V}\mathsf{al}$, $\mathsf{start} \to \mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n))$ for all $n > 0$, $\mathsf{alpha}(n) \to \alpha_i(\mathsf{alpha}(m))$ and $\mathsf{beta}(n) \to \beta_i(\mathsf{beta}(m))$ for all $i \in \{1, \ldots, N\}$, $n > 0$ and $m \geqslant 0$ such that $N \cdot m + i = n$. Termination of the infinite TRS $\overline{\mathcal R}_P$ is easily shown by LPO or dependency pairs." (p. 305), and its Lemma 1 states: "The rewrite relations of $\mathcal R$ and $\overline{\mathcal R}$ are the same." (p. 303).

## Depends on

- [The LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md)
- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)

## Proof depends on

None.

## Expansion

The source proves the lemma with the recursive path order for LCTRSs of Kop and Nishida (Section 6.2, pp. 15–16 of the authors' copy): a precedence on the term symbols and, for each sort of values, a theory symbol interpreted as a well-founded order define relations $s \succsim t\ [\varphi]$ and $s \succ t\ [\varphi]$ on terms under a constraint, and their Theorem 5 states that an LCTRS is terminating if $\ell \succ r\ [\varphi]$ for all of its rules $\ell \to r\ [\varphi]$, with a proof in the appendix of the authors' copy (pp. 23–27). A good expansion adds a page for that order, a page for Theorem 5, and the orientation of each rule of $\mathcal R_P$ that the source's sentence summarizes. Winkler and Middeldorp restate the order as their Definition 10 (FSCD 2018, p. 30:5). A second lead is the source's Example 3 with its Lemma 1; the pages on the [lexicographic path ordering](../../lexicographic-path-ordering.md) assume a finite signature, while $\overline{\mathcal R}_P$ has one constant for each integer.

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 3, proof of Theorem 1, p. 302; Section 4, Lemma 1, p. 303, and Example 3, p. 305; the references, p. 315.
- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, [doi:10.1007/978-3-642-40885-4_24](https://doi.org/10.1007/978-3-642-40885-4_24); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Section 6.2, Theorem 5, pp. 15–16, and the appendix, pp. 23–27.
- S. Winkler and A. Middeldorp, "Completion for Logically Constrained Rewriting", in H. Kirchner (ed.), *3rd International Conference on Formal Structures for Computation and Deduction (FSCD 2018)*, Leibniz International Proceedings in Informatics 108, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2018, pp. 30:1–30:18, [doi:10.4230/LIPIcs.FSCD.2018.30](https://doi.org/10.4230/LIPIcs.FSCD.2018.30); read in the publisher's PDF: Section 3, Definition 10, p. 30:5.
