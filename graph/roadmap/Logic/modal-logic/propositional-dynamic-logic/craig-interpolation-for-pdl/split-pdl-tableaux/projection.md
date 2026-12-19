# Projection of a sequent under an atomic program

For a [sequent](tableau-over-rules.md) $\Gamma$ (a finite set of formulas of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md), possibly containing negated [loaded formulas](loaded-formulas.md)) and an atomic program $a \in \mathcal{P}_0$, the *projection* of $\Gamma$ under $a$ is the sequent

$$
\Gamma_a := \{ \varphi \mid [a]\varphi \in \Gamma \}.
$$

Only positive box formulas $[a]\varphi$ whose outer program is $a$ contribute to $\Gamma_a$; negated formulas (such as $\neg[a]\varphi$ or $\neg\underline{[a]}\xi$), boxes of non-atomic programs, and boxes of atomic programs distinct from $a$ are ignored. When no formula of the form $[a]\varphi$ belongs to $\Gamma$ (in particular when $\Gamma = \emptyset$), $\Gamma_a = \emptyset$.

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Loaded PDL programs and formulas](loaded-formulas.md)
- [Sequents and tableaux over a set of inference rules](tableau-over-rules.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Definition 4.1 and the accompanying example, p. 23:35.
