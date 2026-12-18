# Strongly shadowy words are definable in LTL with most-frequent-letter

**Lemma.** Let $\mathit{wht}, \mathit{shdw} \in \mathrm{AP}$ be distinct atomic propositions. In $\mathrm{LTL}_{\mathbf{F}}[\mathbf{MF}]$ (written $\mathrm{LTL}_{\mathbf{F},\mathbf{MFL}}$ in the source; see [LTL with percentage operators](../ltl-with-percentage-operators.md)), the formula

$$
\psi^{\mathrm{MFL}}_{\mathrm{shadowy}} := \mathit{wht} \wedge \mathbf{G}(\mathit{wht} \leftrightarrow \neg\mathit{shdw}) \wedge \mathbf{G}(\mathit{wht} \to \mathbf{F}\mathit{shdw}) \wedge \mathbf{G}\bigl(\mathbf{MF}\,\mathit{wht} \wedge (\mathit{wht} \leftrightarrow \mathbf{MF}\,\mathit{shdw})\bigr)
$$

defines the language of [strongly shadowy words](strongly-shadowy-word.md): for every nonempty finite word $w$ over $2^{\mathrm{AP}}$, $w \models \psi^{\mathrm{MFL}}_{\mathrm{shadowy}}$ if and only if $w$ is strongly shadowy with respect to $\mathit{wht}$ and $\mathit{shdw}$.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Strongly shadowy words](strongly-shadowy-word.md)

## Proof depends on

None.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 6.2 (printed numbering), Exercise 4 and its proof, p. 93 (Section 4.3, Exercise 4.8 of arXiv:2007.01233v4).
