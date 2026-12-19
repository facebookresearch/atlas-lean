# Shallow subprograms of a PDL program

For each program $\alpha \in \mathcal{P}$ of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md), the finite set $\mathit{Progs}(\alpha) \subseteq \mathcal{P}$ of *shallow subprograms* of $\alpha$ is defined by recursion on the program structure of $\alpha$:

$$
\begin{aligned}
\mathit{Progs}(a) &:= \{a\}, \\
\mathit{Progs}(\tau?) &:= \{\tau?\}, \\
\mathit{Progs}(\alpha \cup \beta) &:= \{\alpha \cup \beta\} \cup \mathit{Progs}(\alpha) \cup \mathit{Progs}(\beta), \\
\mathit{Progs}(\alpha; \beta) &:= \{\alpha; \beta\} \cup \mathit{Progs}(\alpha) \cup \mathit{Progs}(\beta), \\
\mathit{Progs}(\alpha^*) &:= \{\alpha^*\} \cup \mathit{Progs}(\alpha),
\end{aligned}
$$

where $a \in \mathcal{P}_0$, $\tau \in \mathcal{F}$, and $\alpha, \beta \in \mathcal{P}$. Programs nested inside a test formula $\tau$ are not collected by $\mathit{Progs}(\tau?)$.

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Definition 2.4, p. 23:7, and Example 2.5(b), p. 23:8.
