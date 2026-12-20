# Letter transfer from white positions to shadows in LTL with past half

**Lemma.** Let $\mathit{wht}, \mathit{shdw} \in \mathrm{AP}$ be distinct atomic propositions and let $\sigma, \tilde\sigma \in \mathrm{AP} \setminus \{\mathit{wht}, \mathit{shdw}\}$ be distinct. In $\mathrm{LTL}_{\mathbf{F}}[\mathbf{H}]$ ([LTL with percentage operators](../ltl-with-percentage-operators.md)), there is a formula $\varphi^{\mathrm{trans}}_{\sigma \leadsto \tilde\sigma}$ such that for every nonempty finite word $w$ over $2^{\mathrm{AP}}$, $w \models \varphi^{\mathrm{trans}}_{\sigma \leadsto \tilde\sigma}$ if and only if:

1. $w$ is [shadowy](shadowy-word.md);
2. only white (even) positions of $w$ may be labelled with $\sigma$, and only shadow (odd) positions of $w$ may be labelled with $\tilde\sigma$;
3. for every even position $p < |w|$, $w, p \models \sigma \iff w, p + 1 \models \tilde\sigma$.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Shadowy words](shadowy-word.md)

## Proof depends on

- [Shadowy words are definable in LTL with past half](shadowy-words-definable-in-ltl-half.md)
- [Prefix-count characterization of letter transfer on shadowy words](letter-transfer-characterization-on-shadowy-words.md)

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 3, Exercise 2 and its solution, pp. 87–88 (Exercise 3.3 of arXiv:2007.01233v4).
