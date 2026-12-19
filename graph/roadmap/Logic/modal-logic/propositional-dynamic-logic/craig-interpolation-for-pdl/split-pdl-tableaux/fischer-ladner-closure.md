# Single negation and Fischer–Ladner closure for PDL

For a formula $\varphi$ of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md), the *single negation* ${\sim}\varphi \in \mathcal{F}$ is defined by

$$
{\sim}\varphi := \begin{cases}
\psi & \text{if } \varphi \text{ is of the form } \neg\psi, \\
\neg\varphi & \text{otherwise.}
\end{cases}
$$

A set $X \subseteq \mathcal{F}$ is *closed under single negations* if $\varphi \in X$ implies ${\sim}\varphi \in X$ for every $\varphi \in \mathcal{F}$.

A set $X \subseteq \mathcal{F}$ is *Fischer–Ladner closed* if it is closed under single negations and under subformulas (every formula occurring in a member of $X$, including inside tests, belongs to $X$) and satisfies, for all $\alpha, \beta \in \mathcal{P}$ and $\varphi \in \mathcal{F}$:

$$
\begin{aligned}
[\alpha \cup \beta]\varphi \in X &\implies [\alpha]\varphi \in X \text{ and } [\beta]\varphi \in X, \\
[\alpha; \beta]\varphi \in X &\implies [\alpha][\beta]\varphi \in X, \\
[\alpha^*]\varphi \in X &\implies [\alpha][\alpha^*]\varphi \in X.
\end{aligned}
$$

For any set $X \subseteq \mathcal{F}$, its *Fischer–Ladner closure* $\mathit{FL}(X)$ is the smallest Fischer–Ladner closed subset of $\mathcal{F}$ containing $X$. For a single formula $\varphi$, write $\mathit{FL}(\varphi)$ for $\mathit{FL}(\{\varphi\})$; for the empty set, $\mathit{FL}(\emptyset) = \emptyset$.

## Remarks

The source's claims beyond the statement above. The source notes that this definition is adapted from Blackburn, de Rijke and Venema, *Modal Logic*, 2001, Definition 4.79 (not read; unverified), and states that $\mathit{FL}(X)$ is finite for every finite set $X$, citing Fischer and Ladner (1979), Theorem 3.2 (not read; unverified), and Harel, Kozen and Tiuryn (2000), Section 6.1 (not read; unverified) (pp. 23:8–23:9).

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 2.1, p. 23:7 (subformulas), and Definitions 2.8–2.9, pp. 23:8–23:9.
