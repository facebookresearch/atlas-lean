# Diamond execution pairs for PDL programs

For every program $\alpha \in \mathcal{P}$ of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md), define by recursion on the shallow program structure of $\alpha$ the finite set $D_\alpha$ of pairs $(X, \vec{\delta})$, where $X \subseteq \mathit{Tests}(\alpha)$ is a subset of the [shallow tests](shallow-tests.md) of $\alpha$ and $\vec{\delta}$ is a finite list of [shallow subprograms](shallow-subprograms.md) in $\mathit{Progs}(\alpha)$:

$$
\begin{aligned}
D_a &:= \{ (\emptyset, a) \}, \\
D_{\tau?} &:= \{ (\{\tau\}, \varepsilon) \}, \\
D_{\alpha \cup \beta} &:= D_\alpha \cup D_\beta, \\
D_{\alpha; \beta} &:= \{ (X, \vec{\delta}\beta) \mid (X, \vec{\delta}) \in D_\alpha,\ \vec{\delta} \neq \varepsilon \} \\
&\quad \cup \{ (X \cup Y, \vec{\delta}) \mid (X, \varepsilon) \in D_\alpha,\ (Y, \vec{\delta}) \in D_\beta \}, \\
D_{\alpha^*} &:= \{ (\emptyset, \varepsilon) \} \cup \{ (X, \vec{\delta}\alpha^*) \mid (X, \vec{\delta}) \in D_\alpha,\ \vec{\delta} \neq \varepsilon \},
\end{aligned}
$$

where $a \in \mathcal{P}_0$, $\tau \in \mathcal{F}$, $\varepsilon$ is the empty list, and $\vec{\delta}\beta$ (respectively $\vec{\delta}\alpha^*$) appends $\beta$ (respectively $\alpha^*$) to the right end of $\vec{\delta}$.

In the clause for $D_{\alpha^*}$, requiring $\vec{\delta} \neq \varepsilon$ excludes pairs that would regenerate $\alpha^*$ after an empty execution of $\alpha$.

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Shallow tests of a PDL program](shallow-tests.md)
- [Shallow subprograms of a PDL program](shallow-subprograms.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Definition 3.16, p. 23:27.
