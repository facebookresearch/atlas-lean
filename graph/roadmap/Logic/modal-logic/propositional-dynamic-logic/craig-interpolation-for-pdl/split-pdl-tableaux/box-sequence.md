# Box sequence of a list of PDL programs

Write $\varepsilon$ for the empty list of programs and $\alpha\vec{\beta}$ for the list obtained by prepending a program $\alpha$ to a finite list $\vec{\beta}$ of programs. Given a finite list $\vec{\alpha}$ of programs and a formula $\varphi$ of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md), the formula $\Box(\vec{\alpha}, \varphi) \in \mathcal{F}$ is defined by recursion on $\vec{\alpha}$:

$$
\begin{aligned}
\Box(\varepsilon, \varphi) &:= \varphi, \\
\Box(\alpha\vec{\beta}, \varphi) &:= [\alpha]\Box(\vec{\beta}, \varphi).
\end{aligned}
$$

Thus for a list $\alpha_1 \cdots \alpha_n$ ($n \ge 0$), $\Box(\alpha_1 \cdots \alpha_n, \varphi)$ is $[\alpha_1]\cdots[\alpha_n]\varphi$, reducing to $\varphi$ when $n = 0$.

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 2, p. 23:6 (list notation), and Definition 2.6, p. 23:8.
