# Decorating letter-transfer models preserves strong shadowiness

**Lemma.** Let $\mathit{wht}, \mathit{shdw} \in \mathrm{AP}$ be distinct atomic propositions, let $\sigma, \tilde\sigma \in \mathrm{AP} \setminus \{\mathit{wht}, \mathit{shdw}\}$ be distinct, let $\varphi := [\mathit{wht} \wedge \sigma] \vee [\mathit{shdw} \wedge \neg\tilde\sigma]$, and let $p_\varphi \in \mathrm{AP} \setminus \{\mathit{wht}, \mathit{shdw}, \sigma, \tilde\sigma\}$ be a fresh atomic proposition. Let $w$ be a [strongly shadowy word](strongly-shadowy-word.md) over $2^{\mathrm{AP}}$ with no occurrences of $p_\varphi$ in which only white (even) positions may be labelled with $\sigma$, only shadow (odd) positions may be labelled with $\tilde\sigma$, and every even position $p < |w|$ satisfies $w, p \models \sigma \iff w, p + 1 \models \tilde\sigma$. Then the word $w'$ obtained from $w$ by adding $p_\varphi$ to the label of every position $j < |w|$ satisfying $w, j \models \varphi$ is strongly shadowy.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Strongly shadowy words](strongly-shadowy-word.md)

## Proof depends on

- [Prefix-count characterization of letter transfer on shadowy words](letter-transfer-characterization-on-shadowy-words.md)

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 6.3 (printed numbering), Lemma 6, p. 94 (Section 4.4, Lemma 4.11 and its proof in arXiv:2007.01233v4; the source writes the letter-transfer hypothesis on $w$ as $w \models \varphi^{\mathrm{trans}}_{\sigma \leadsto \tilde\sigma}$, equivalent by Exercise 2).
