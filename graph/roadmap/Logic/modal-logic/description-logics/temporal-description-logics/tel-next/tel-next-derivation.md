# Derivations from TEL◯ knowledge bases

Let $\mathsf{N_N}$ be a countably infinite set of *named nulls*, disjoint from the individual names $\mathsf{N_I}$ of [TBoxes of TEL◯](tel-next-tbox.md). Let $\mathcal T$ be a TEL◯-TBox and $\mathcal A$ a [temporal ABox](temporal-abox.md). A *derivation* of a fact $A(a, n)$ from $\mathcal A \cup \mathcal T$ is a finite sequence $(\mathcal F_0, \dots, \mathcal F_m)$ of sets of facts and concept inclusions with $\mathcal F_0 = \mathcal A \cup \mathcal T$ and $A(a, n) \in \mathcal F_m$ such that, for $1 \le i \le m$, $\mathcal F_i$ is obtained from $\mathcal F_{i-1}$ by choosing an instance of one of the following rules whose premises all belong to $\mathcal F_{i-1}$ and adding its conclusions:

1. from $r(a, b, n)$ with $r \in \mathsf{N_R^{rig}}$, and any $k \in \mathbb Z$, conclude $r(a, b, k)$;
2. from $A(a, n)$ and $A \sqsubseteq \bigcirc^k B$, conclude $B(a, n + k)$;
3. from $A(a, n)$, $A'(a, n)$ and $A \sqcap A' \sqsubseteq B$, conclude $B(a, n)$;
4. from $r(a, b, n)$, $A(b, n)$ and $\exists r.A \sqsubseteq B$, conclude $B(a, n)$;
5. from $A(a, n)$ and $A \sqsubseteq \exists r.B$, conclude $r(a, b, n)$ and $B(b, n)$, where $b \in \mathsf{N_N}$ is fresh: it occurs in no fact of $\mathcal F_{i-1}$.

In these rules $a$ and $b$ range over $\mathsf{N_I} \cup \mathsf{N_N}$, $A, A', B$ over concept names, $r$ over role names and $n, k$ over $\mathbb Z$. One writes $(\mathcal T, \mathcal A) \vdash A(a, n)$ if there is a derivation of $A(a, n)$ from $\mathcal A \cup \mathcal T$.

## Remarks

The source's claims beyond the statement above. In Appendix C (p. 11) the source extends derivations to facts $A(b, n)$ with $b \in \mathsf{N_N}$, derived from a set $\mathcal F_0$ of formulas in which $b$ occurs. The rules above are the source's rules (2)–(6), in that order (Section 2.1, p. 2). The page reads the freshness of $b$ in the fifth rule as in the source's proof of Lemma D.1, which rules out that a null introduced as fresh at one step already occurs in an earlier set of the derivation (Appendix D.1, p. 11).

## Depends on

- [TBoxes of the temporal description logic TEL◯](tel-next-tbox.md)
- [Temporal ABoxes](temporal-abox.md)

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Section 2.1, paragraph "Derivations", rules (2)–(6), p. 2, and Appendix C, paragraph "Derivations", p. 11.
