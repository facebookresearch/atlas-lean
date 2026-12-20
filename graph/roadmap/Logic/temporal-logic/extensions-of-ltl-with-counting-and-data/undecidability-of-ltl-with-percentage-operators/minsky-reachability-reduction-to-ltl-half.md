# Minsky machine reachability reduces to satisfiability of LTL with past half

**Theorem (Bednarczyk and Michaliszyn).** Let $\mathcal{A} = (Q, q_0, \delta)$ be a [deterministic Minsky machine](deterministic-minsky-machine-run.md) and let $\mathsf{q} \in Q$. Fix distinct atomic propositions $\mathit{wht}, \mathit{shdw} \in \mathrm{AP}$, let $\Sigma_{\mathcal{A}} \subseteq \mathrm{AP} \setminus \{\mathit{wht}, \mathit{shdw}\}$ consist of pairwise distinct atomic propositions $\mathit{from}_q, \mathit{to}_q$ ($q \in Q$), $f\mathit{Val}_c, s\mathit{Val}_c$ ($c \in \{0, +\}$), and $f\mathit{OP}_{\mathit{op}}, s\mathit{OP}_{\mathit{op}}$ ($\mathit{op} \in \{-1, 0, 1\}$), and fix an injective choice of shadow copies $\widetilde{\Sigma_{\mathcal{A}}} = \{\tilde\sigma : \sigma \in \Sigma_{\mathcal{A}}\} \subseteq \mathrm{AP} \setminus (\Sigma_{\mathcal{A}} \cup \{\mathit{wht}, \mathit{shdw}\})$. Then from $\mathcal{A}$ one can effectively compute an $\mathrm{LTL}_{\mathbf{F}}[\mathbf{H}]$ formula $\psi_{\mathcal{A}}$ over the finite alphabet $\Sigma_{\mathcal{A}} \cup \widetilde{\Sigma_{\mathcal{A}}} \cup \{\mathit{wht}, \mathit{shdw}\}$ (see [LTL with percentage operators](../ltl-with-percentage-operators.md)) such that:

1. every model $w$ of $\psi_{\mathcal{A}}$ is [truly $\Sigma_{\mathcal{A}}$-shadowy](truly-sigma-shadowy-word.md), and for every even position $2i < |w|$ the set $w_{2i} \cap \Sigma_{\mathcal{A}}$ equals $\{\mathit{from}_q, f\mathit{Val}_f, s\mathit{Val}_s, f\mathit{OP}_{\bar f}, s\mathit{OP}_{\bar s}, \mathit{to}_{q_N}\}$ for a unique tuple $(q, f, s, \bar f, \bar s, q_N)$, so that the decoded word $\mathrm{run}(w)$ of length $|w|/2$ with $(\mathrm{run}(w))_i = (q, f, s, \bar f, \bar s, q_N)$ is uniquely defined and is a run of $\mathcal{A}$;
2. for every run $w^{\mathcal{A}}$ of $\mathcal{A}$, there is a model $w$ of $\psi_{\mathcal{A}}$ whose position labels are subsets of $\Sigma_{\mathcal{A}} \cup \widetilde{\Sigma_{\mathcal{A}}} \cup \{\mathit{wht}, \mathit{shdw}\}$ and that satisfies $\mathrm{run}(w) = w^{\mathcal{A}}$;
3. letting $\psi_{\mathcal{A}}^{\mathsf{q}} := \psi_{\mathcal{A}} \wedge \mathbf{F}\,\mathit{to}_{\mathsf{q}}$, every model of $\psi_{\mathcal{A}}^{\mathsf{q}}$ is [shadowy](shadowy-word.md), and $\psi_{\mathcal{A}}^{\mathsf{q}}$ is satisfiable over nonempty finite words if and only if $\mathcal{A}$ reaches $\mathsf{q}$.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Shadowy words](shadowy-word.md)
- [Truly Σ-shadowy words](truly-sigma-shadowy-word.md)
- [Deterministic Minsky machines and transition runs](deterministic-minsky-machine-run.md)

## Proof depends on

- [Truly Σ-shadowy words are definable in LTL with past half](truly-sigma-shadowy-words-definable-in-ltl-half.md)
- [Equicardinality of past occurrences on truly Σ-shadowy words](equicardinality-on-truly-shadowy-words.md)

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 4.1, Fact 5, Lemma 2, Lemma 3, Fact 6 and the paragraph before Theorem 1, pp. 90–92 (Section 4.1, Fact 4.1, Lemmas 4.2–4.3 and Fact 4.4 of arXiv:2007.01233v4; the counter-consistency conjunct uses white-guarded biconditionals $\mathbf{G}(\mathit{wht} \to (f\mathit{Val}_0 \leftrightarrow \psi_{\#f\mathit{OP}_{+1} = \#f\mathit{OP}_{-1}}))$ and the symmetric conjunct for $s\mathit{Val}_0$, matching p. 92 and the proof of Lemma 4.3 rather than the one-way implication printed on p. 91).
