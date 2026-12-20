# Strongly shadowy words

Let $\mathit{wht}, \mathit{shdw} \in \mathrm{AP}$ be fixed distinct atomic propositions, and let $\mathbf{MF}$ (written $\mathbf{MFL}$ in the source) be the most-frequent-letter-in-the-past operator of [LTL with percentage operators](../ltl-with-percentage-operators.md).

**Definition.** A [shadowy word](shadowy-word.md) $w$ over $2^{\mathrm{AP}}$ is *strongly shadowy* (with respect to $\mathit{wht}$ and $\mathit{shdw}$) if:

1. at every even position $i < |w|$, both $\mathit{wht}$ and $\mathit{shdw}$ are among the most frequent letters in the strict past of $i$, that is, $w, i \models \mathbf{MF}\,\mathit{wht}$ and $w, i \models \mathbf{MF}\,\mathit{shdw}$;
2. at every odd position $i < |w|$, the letter $\mathit{wht}$ is among the most frequent letters in the strict past of $i$, that is, $w, i \models \mathbf{MF}\,\mathit{wht}$.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Shadowy words](shadowy-word.md)

## Proof depends on

None.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 6.2 (printed numbering), p. 93 (Section 4.3 of arXiv:2007.01233v4).
