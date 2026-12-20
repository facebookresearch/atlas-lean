# Truly Σ-shadowy words are definable in LTL with past half

**Lemma.** Let $\mathit{wht}, \mathit{shdw} \in \mathrm{AP}$ be distinct atomic propositions, let $\Sigma \subseteq \mathrm{AP} \setminus \{\mathit{wht}, \mathit{shdw}\}$ be a finite set, and fix an injective choice of shadow copies $\tilde\sigma \in \mathrm{AP} \setminus (\Sigma \cup \{\mathit{wht}, \mathit{shdw}\})$ for $\sigma \in \Sigma$. In $\mathrm{LTL}_{\mathbf{F}}[\mathbf{H}]$ ([LTL with percentage operators](../ltl-with-percentage-operators.md)), there is a formula $\psi^{\mathrm{truly}-\Sigma}_{\mathrm{shadowy}}$ defining the language of [truly $\Sigma$-shadowy words](truly-sigma-shadowy-word.md): for every nonempty finite word $w$ over $2^{\mathrm{AP}}$, $w \models \psi^{\mathrm{truly}-\Sigma}_{\mathrm{shadowy}}$ if and only if $w$ is truly $\Sigma$-shadowy.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Truly Σ-shadowy words](truly-sigma-shadowy-word.md)

## Proof depends on

- [Shadowy words are definable in LTL with past half](shadowy-words-definable-in-ltl-half.md)
- [Letter transfer from white positions to shadows in LTL with past half](letter-transfer-definable-in-ltl-half.md)

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 3, Corollary 1 and the preceding paragraph, p. 88 (Corollary 3.6 of arXiv:2007.01233v4).
