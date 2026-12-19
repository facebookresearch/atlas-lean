# Parallel rewriting for an LCTRS

Let $\mathcal R$ be a [logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md) over a many-sorted signature $\mathcal F = \mathcal F_{te} \cup \mathcal F_{th}$ with calculation rules $\mathcal R_{ca}$, and write $\mathcal R_{rc} = \mathcal R \cup \mathcal R_{ca}$. The *parallel rewrite relation* $\Rightarrow_{\mathcal R}$ on terms is the least relation closed under the following three clauses:

1. $x \Rightarrow_{\mathcal R} x$ for every variable $x$;
2. $f(s_1, \ldots, s_n) \Rightarrow_{\mathcal R} f(t_1, \ldots, t_n)$ for every function symbol $f \in \mathcal F$ of arity $n \ge 0$ and all terms $s_1, \ldots, s_n, t_1, \ldots, t_n$ such that $s_i \Rightarrow_{\mathcal R} t_i$ for all $1 \le i \le n$ (in particular, $c \Rightarrow_{\mathcal R} c$ for every constant $c$ of arity $0$);
3. $\ell\sigma \Rightarrow_{\mathcal R} r\sigma$ whenever $\ell \to r\ [\varphi] \in \mathcal R_{rc}$ and $\sigma$ is a substitution that respects $\ell \to r\ [\varphi]$.

## Remarks

Schöpf, Mitterwallner and Middeldorp give this three-clause inductive definition using $\mathcal R_{rc} = \mathcal R \cup \mathcal R_{ca}$ (IJCAR 2024, Section 6, Definition 7, p. 309). Schöpf and Middeldorp state the same relation with calculation steps as a separate fourth clause: $f(v_1, \ldots, v_n) \Rightarrow_{\mathcal R} v$ for $f \in \mathcal F_{th} \setminus \mathcal{V}\!al$, values $v_1, \ldots, v_n \in \mathcal{V}\!al$ and $v = [\![f(v_1, \ldots, v_n)]\!]$ (CADE 2023, Section 4, Definition 7, p. 483). Kop and Nishida use the parallel extension of $\to_{\mathcal R}$ without defining it further (authors' copy, Appendix A.3, p. 22). The sources write a barred arrow for the relation; this page writes $\Rightarrow_{\mathcal R}$.

## Depends on

- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)

## Proof depends on

None.

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 6, Definition 7, p. 309.
- J. Schöpf and A. Middeldorp, "Confluence Criteria for Logically Constrained Rewrite Systems", in B. Pientka and C. Tinelli (eds.), *Automated Deduction – CADE 29*, Lecture Notes in Artificial Intelligence 14132, Springer, 2023, pp. 474–490, [doi:10.1007/978-3-031-38499-8_27](https://doi.org/10.1007/978-3-031-38499-8_27); read in the publisher's open-access PDF, whose page numbers are used: Section 4, Definition 7, p. 483.
- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Appendix A.3, p. 22.
