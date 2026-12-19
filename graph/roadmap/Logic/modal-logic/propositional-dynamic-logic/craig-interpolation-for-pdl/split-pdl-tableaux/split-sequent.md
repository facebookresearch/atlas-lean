# Split sequents

A *split sequent* is an ordered pair $(\Gamma_1, \Gamma_2)$ of [sequents](tableau-over-rules.md), written $\Gamma_1; \Gamma_2$, where each component $\Gamma_i$ ($i \in \{1, 2\}$) is a finite subset of $\mathcal{F} \cup \neg\underline{\mathcal{F}}$ (formulas of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md) together with negated [loaded formulas](loaded-formulas.md) $\neg\xi$ for payloads $\xi \in \underline{\mathcal{F}}$; written informally in Definition 8.1 as finite sets from $\mathcal{F} \cup \underline{\mathcal{F}}$), subject to the *single-loaded-formula invariant*: there is at most one pair $(i,\neg\xi)$ with $i \in \{1,2\}$, $\xi \in \underline{\mathcal{F}}$ and $\neg\xi \in \Gamma_i$. The same entry on both sides counts twice. The component $\Gamma_1$ is the *first* (or *left*) *component*, and $\Gamma_2$ is the *second* (or *right*) *component*.

For each $i \in \{1, 2\}$, the component $\Gamma_i$ is *loaded* if it contains a negated loaded formula $\neg\xi$ ($\xi \in \underline{\mathcal{F}}$), and *unloaded* (or *free*, i.e., $\Gamma_i \subseteq \mathcal{F}$) otherwise. By the single-loaded-formula invariant, at most one component of $\Gamma_1; \Gamma_2$ is loaded; when $\Gamma_i$ is loaded, it contains a unique negated loaded formula $\neg\xi$ (with unique payload $\xi \in \underline{\mathcal{F}}$) and the opposite component $\Gamma_{3-i}$ is free. In particular, no split sequent has a negated loaded formula in each component (even the same formula) or two distinct negated loaded formulas in the same component. Either or both components may be empty, and the pair is ordered ($\Gamma_1; \Gamma_2$ is distinct from $\Gamma_2; \Gamma_1$ whenever $\Gamma_1 \neq \Gamma_2$).

## Remarks

The source's claims beyond the statement above. Definition 8.1 (p. 23:65) defines a split sequent as any pair of finite sets of formulas from $\mathcal{F} \cup \underline{\mathcal{F}}$, without placing the single-loaded-formula restriction inside that definition. This page adds the single-loaded-formula restriction directly to the definition of a split sequent to record the property the source states in Section 7.2 (p. 23:61: the tableau rules have the property that at most one component contains a loaded formula; p. 23:62: the modal rule is applied to the unique loaded formula in the loaded component) and uses in Section 9.2 (Definition 9.8, p. 23:76: the unique loaded formula in a basic loaded component).

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Loaded PDL programs and formulas](loaded-formulas.md)
- [Sequents and tableaux over a set of inference rules](tableau-over-rules.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 7.2, pp. 23:61–23:62 (at most one component contains a loaded formula, and the unique loaded formula in the loaded component), Section 8, Definition 8.1, p. 23:65, and Section 9.2, Definition 9.8, pp. 23:76–23:77 (unique loaded formula in a basic loaded component).
