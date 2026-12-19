# Past half and most-frequent-letter coincide at even positions of strongly shadowy words

**Lemma.** Let $\mathit{wht}, \mathit{shdw} \in \mathrm{AP}$ be distinct atomic propositions, and let $\mathbf{H}$ and $\mathbf{MF}$ (written $\mathbf{Half}$ and $\mathbf{MFL}$ in the source) be the operators of [LTL with percentage operators](../ltl-with-percentage-operators.md). For every [strongly shadowy word](strongly-shadowy-word.md) $w$ over $2^{\mathrm{AP}}$, every even position $2i < |w|$, and every atomic proposition $\sigma \in \mathrm{AP}$,

$$
w, 2i \models \mathbf{H}\,\sigma \iff w, 2i \models \mathbf{MF}\,\sigma.
$$

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Strongly shadowy words](strongly-shadowy-word.md)

## Proof depends on

None.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 6.2 (printed numbering), Lemma 4, p. 93 (Section 4.3, Lemma 4.9 of arXiv:2007.01233v4).
