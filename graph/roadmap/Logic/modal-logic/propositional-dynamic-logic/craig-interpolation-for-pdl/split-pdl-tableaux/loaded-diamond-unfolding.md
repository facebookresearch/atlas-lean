# Loaded diamond unfolding for PDL programs

For every program $\alpha \in \mathcal{P}$ of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md) and every possibly [loaded formula](loaded-formulas.md) $\xi \in \mathcal{F} \cup \underline{\mathcal{F}}$, the *loaded diamond unfolding* of $(\alpha, \xi)$ is the finite set of sequents

$$
\underline{\mathsf{unfold}}_\Diamond(\alpha, \xi) := \{ X \cup \{ \neg\underline{\Box}(\vec{\delta}, \xi) \} \mid (X, \vec{\delta}) \in D_\alpha \},
$$

where $D_\alpha$ is the set of [diamond execution pairs](diamond-unfolding-pairs.md) of $\alpha$ and $\underline{\Box}(\vec{\delta}, \xi)$ is the [loaded box sequence](loaded-box-sequence.md) of $\vec{\delta}$ and $\xi$.

Each $X$ in a pair $(X, \vec{\delta}) \in D_\alpha$ consists of unloaded formulas in $\mathcal{F}$. When $\vec{\delta} = \varepsilon$ and the payload $\xi \in \mathcal{F}$ is unloaded, the sequent entry $\neg\underline{\Box}(\varepsilon, \xi) = \neg\xi \in \mathcal{F}$ is unloaded and $X \cup \{\neg\xi\}$ is free; whenever $\vec{\delta} \neq \varepsilon$ or $\xi \in \underline{\mathcal{F}}$, $\neg\underline{\Box}(\vec{\delta}, \xi) \in \neg\underline{\mathcal{F}}$ is a single negated loaded formula with payload $\underline{\Box}(\vec{\delta}, \xi) \in \underline{\mathcal{F}}$. Thus every sequent in $\underline{\mathsf{unfold}}_\Diamond(\alpha, \xi)$ contains at most one negated loaded formula.

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Diamond execution pairs for PDL programs](diamond-unfolding-pairs.md)
- [Loaded PDL programs and formulas](loaded-formulas.md)
- [Loaded box sequence of a list of PDL programs](loaded-box-sequence.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Definition 3.31, p. 23:32.
