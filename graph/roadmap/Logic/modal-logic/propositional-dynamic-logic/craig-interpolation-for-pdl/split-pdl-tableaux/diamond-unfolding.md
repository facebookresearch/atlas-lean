# Diamond unfolding for PDL programs

For every program $\alpha \in \mathcal{P}$ and every formula $\psi \in \mathcal{F}$ of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md), the *diamond unfolding* of $(\alpha, \psi)$ is the finite set of sequents

$$
\mathsf{unfold}_\Diamond(\alpha, \psi) := \{ X \cup \{ \neg\Box(\vec{\delta}, \psi) \} \mid (X, \vec{\delta}) \in D_\alpha \},
$$

where $D_\alpha$ is the set of [diamond execution pairs](diamond-unfolding-pairs.md) of $\alpha$ and $\Box(\vec{\delta}, \psi)$ is the [box sequence](box-sequence.md) of $\vec{\delta}$ and $\psi$.

When $\vec{\delta} = \varepsilon$, $\neg\Box(\varepsilon, \psi) = \neg\psi$. The operation is defined for every $\alpha \in \mathcal{P}$, including atomic programs (for which $\mathsf{unfold}_\Diamond(a, \psi) = \{\{\neg[a]\psi\}\}$), though the local diamond rule applies it only to non-atomic $\alpha$.

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Box sequence of a list of PDL programs](box-sequence.md)
- [Diamond execution pairs for PDL programs](diamond-unfolding-pairs.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Definition 3.17, p. 23:27, and the remark before Lemma 3.23, p. 23:28.
