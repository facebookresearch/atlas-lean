# Split sequents

A *split sequent* is an ordered pair $(\Gamma_1, \Gamma_2)$ of [sequents](tableau-over-rules.md), written $\Gamma_1; \Gamma_2$, where each component $\Gamma_i$ ($i \in \{1, 2\}$) is a finite set of formulas of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md) possibly containing negated [loaded formulas](loaded-formulas.md) (written in the source as finite sets from $\mathcal{F} \cup \underline{\mathcal{F}}$). The component $\Gamma_1$ is the *first* (or *left*) *component*, and $\Gamma_2$ is the *second* (or *right*) *component*.

For each $i \in \{1, 2\}$, the component $\Gamma_i$ is *loaded* if it contains a loaded formula (in the split tableau rules, a negated loaded formula $\neg\xi$ with $\xi \in \underline{\mathcal{F}}$), and *unloaded* (or *free*) otherwise. Either or both components may be empty, and the pair is ordered ($\Gamma_1; \Gamma_2$ is distinct from $\Gamma_2; \Gamma_1$ whenever $\Gamma_1 \neq \Gamma_2$).

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Loaded PDL programs and formulas](loaded-formulas.md)
- [Sequents and tableaux over a set of inference rules](tableau-over-rules.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 8, Definition 8.1, p. 23:65.
