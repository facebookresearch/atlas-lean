# Closed and open sequents

A [sequent](tableau-over-rules.md) $\Gamma$ (over [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md), possibly containing negated [loaded formulas](loaded-formulas.md)) is *closed* if $\bot \in \Gamma$, or $\{\varphi, \neg\varphi\} \subseteq \Gamma$ for some formula $\varphi$. A sequent that is not closed is *open*; in particular, the empty sequent $\emptyset$ is open.

A node $t$ in a [tableau](tableau-over-rules.md) $\mathcal{T} = (V, \lessdot, r, \Lambda, L)$ is *closed* if its label $\Lambda(t)$ is closed, and *open* if $\Lambda(t)$ is open.

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Loaded PDL programs and formulas](loaded-formulas.md)
- [Sequents and tableaux over a set of inference rules](tableau-over-rules.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Definition 4.6, p. 23:36.
