# PDL formulas and programs with negation and conjunction

Fix a countably infinite set $\mathcal{F}_0$ of *proposition letters* (atoms) and a countably infinite set $\mathcal{P}_0$ of *atomic programs*. The set $\mathcal{F}$ of *PDL formulas* and the set $\mathcal{P}$ of *PDL programs* are defined by mutual recursion as follows:

$$
\begin{aligned}
\mathcal{F} \ni \varphi, \psi, \tau &::= \bot \mid p \mid \neg \varphi \mid \varphi \wedge \psi \mid [\alpha]\varphi, \\
\mathcal{P} \ni \alpha, \beta &::= a \mid \tau? \mid \alpha \cup \beta \mid \alpha; \beta \mid \alpha^*,
\end{aligned}
$$

where $p \in \mathcal{F}_0$ and $a \in \mathcal{P}_0$. The program constructors $\tau?$, $\alpha \cup \beta$, $\alpha; \beta$ and $\alpha^*$ are called *test*, *non-deterministic choice*, *sequential composition* and *iteration*, respectively; a program is *atomic* when it lies in $\mathcal{P}_0$ and *non-atomic* (or *complex*) otherwise. The remaining connectives $\vee$, $\to$ and $\leftrightarrow$ are defined as usual in terms of $\neg$ and $\wedge$.

The *subformulas* of a formula $\varphi$ (respectively, of a program $\alpha$) are the formulas occurring in $\varphi$ (respectively, in $\alpha$), including formulas inside tests; the *subprograms* of a formula $\varphi$ (respectively, of a program $\alpha$) are the programs occurring in $\varphi$ (respectively, in $\alpha$), likewise including programs inside tests.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 2.1, Definition 2.1 and the accompanying definitions of subformulas and subprograms, pp. 23:6–23:7.
