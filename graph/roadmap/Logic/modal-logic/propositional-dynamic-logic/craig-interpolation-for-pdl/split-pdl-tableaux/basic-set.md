# Basic sets of PDL formulas

A set $X \subseteq \mathcal{F}$ of formulas of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md) is *basic* if every formula in $X$ has one of the six forms

$$
\bot, \quad \neg\bot, \quad p, \quad \neg p, \quad [a]\varphi, \quad \neg[a]\varphi,
$$

where $p \in \mathcal{F}_0$ is a proposition letter, $a \in \mathcal{P}_0$ is an atomic program, and $\varphi \in \mathcal{F}$ is any PDL formula.

In particular, the empty set $\emptyset$ is basic, and a formula $[a]\varphi$ or $\neg[a]\varphi$ with atomic $a$ is permitted in a basic set regardless of the syntactic complexity of $\varphi$.

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Definition 2.10, p. 23:9.
