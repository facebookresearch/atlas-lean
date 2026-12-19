# Loaded box sequence of a list of PDL programs

Given a finite list $\vec{\alpha}$ of programs of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md) and a possibly [loaded formula](loaded-formulas.md) $\xi \in \mathcal{F} \cup \underline{\mathcal{F}}$, the possibly loaded formula $\underline{\Box}(\vec{\alpha}, \xi) \in \mathcal{F} \cup \underline{\mathcal{F}}$ is defined by recursion on $\vec{\alpha}$:

$$
\begin{aligned}
\underline{\Box}(\varepsilon, \xi) &:= \xi, \\
\underline{\Box}(\alpha\vec{\beta}, \xi) &:= [\underline{\alpha}]\underline{\Box}(\vec{\beta}, \xi),
\end{aligned}
$$

where $\varepsilon$ is the empty list and $\alpha\vec{\beta}$ prepends $\alpha$ to $\vec{\beta}$.

When $\vec{\alpha} = \alpha_1 \cdots \alpha_n$ with $n \ge 1$, $\underline{\Box}(\vec{\alpha}, \xi) = [\underline{\alpha_1}]\cdots[\underline{\alpha_n}]\xi \in \underline{\mathcal{F}}$ is loaded; when $\vec{\alpha} = \varepsilon$, $\underline{\Box}(\varepsilon, \xi) = \xi$, which is unloaded if $\xi \in \mathcal{F}$ and loaded if $\xi \in \underline{\mathcal{F}}$.

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Loaded PDL programs and formulas](loaded-formulas.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Definition 3.30 (and its use on possibly loaded $\xi$ in Definition 3.31), p. 23:32.
