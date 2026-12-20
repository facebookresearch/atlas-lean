# Minsky machine reachability reduces to satisfiability of LTL with most-frequent-letter

**Theorem (Bednarczyk and Michaliszyn).** Let $\mathcal{A} = (Q, q_0, \delta)$ be a [deterministic Minsky machine](deterministic-minsky-machine-run.md) and let $\mathsf{q} \in Q$. From $(\mathcal{A}, \mathsf{q})$ one can effectively compute a finite alphabet $\Sigma' \subseteq \mathrm{AP}$ (containing distinct letters $\mathit{wht}, \mathit{shdw}$) and an $\mathrm{LTL}_{\mathbf{F}}[\mathbf{MF}]$ formula $(\psi_{\mathcal{A}}^{\mathsf{q}})^{\mathrm{MFL}}$ over $\Sigma'$ (see [LTL with percentage operators](../ltl-with-percentage-operators.md)) such that:

1. $(\psi_{\mathcal{A}}^{\mathsf{q}})^{\mathrm{MFL}}$ is satisfiable over nonempty finite words in $(2^{\mathrm{AP}})^+$ if and only if $\mathcal{A}$ reaches $\mathsf{q}$;
2. whenever $\mathcal{A}$ reaches $\mathsf{q}$, $(\psi_{\mathcal{A}}^{\mathsf{q}})^{\mathrm{MFL}}$ has a [strongly shadowy](strongly-shadowy-word.md) model whose position labels are subsets of $\Sigma'$.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Strongly shadowy words](strongly-shadowy-word.md)
- [Deterministic Minsky machines and transition runs](deterministic-minsky-machine-run.md)

## Proof depends on

- [Strongly shadowy words are definable in LTL with most-frequent-letter](strongly-shadowy-words-definable-in-ltl-mfl.md)
- [Dehalfication of past-half LTL formulas](dehalfication.md)
- [Dehalfication preserves satisfaction at even positions of strongly shadowy words](dehalfication-soundness.md)
- [Decorating letter-transfer models preserves strong shadowiness](transfer-decoration-preserves-strong-shadowiness.md)
- [Decorating state-continuity models preserves strong shadowiness](state-continuity-decoration-preserves-strong-shadowiness.md)
- [Decorating first-counter zero-test models preserves strong shadowiness](counter-zero-test-decoration-preserves-strong-shadowiness.md)
- [Minsky machine reachability reduces to satisfiability of LTL with past half](minsky-reachability-reduction-to-ltl-half.md)

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 6.3 (printed numbering), Corollaries 3–5 and Lemmas 6–8, pp. 94–95 (Section 4.4, Lemmas 4.11, 4.13, 4.15 and Corollaries 4.12, 4.14, 4.16 of arXiv:2007.01233v4).
