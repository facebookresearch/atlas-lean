# Dehalfication preserves satisfaction at even positions of strongly shadowy words

**Lemma.** Let $\mathit{wht}, \mathit{shdw} \in \mathrm{AP}$ be distinct atomic propositions, let $\varphi$ be an $\mathrm{LTL}_{\mathbf{F}}[\mathbf{H}]$ formula ([LTL with percentage operators](../ltl-with-percentage-operators.md)) without nested $\mathbf{H}$ operators and without the $\mathbf{F}$ modality, let $\Lambda$ be the set of all formulas $\lambda$ such that $\mathbf{H}\,\lambda$ occurs in $\varphi$, and let $\mathsf{dehalf}(\varphi)$ be the [dehalfication](dehalfication.md) of $\varphi$ with fresh atomic propositions $\{p_\lambda : \lambda \in \Lambda\}$. If $w$ is a [strongly shadowy word](strongly-shadowy-word.md) over $2^{\mathrm{AP}}$ satisfying

$$
w \models \bigwedge_{\lambda \in \Lambda} \mathbf{G}(p_\lambda \leftrightarrow \lambda),
$$

then for every even position $2p < |w|$, $w, 2p \models \mathsf{dehalf}(\varphi)$ implies $w, 2p \models \varphi$. Moreover, $w \models \mathbf{G}(\mathit{wht} \to \mathsf{dehalf}(\varphi))$ implies $w \models \mathbf{G}(\mathit{wht} \to \varphi)$.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Strongly shadowy words](strongly-shadowy-word.md)
- [Dehalfication of past-half LTL formulas](dehalfication.md)

## Proof depends on

- [Past half and most-frequent-letter coincide at even positions of strongly shadowy words](half-equiv-mfl-on-strongly-shadowy-words.md)

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 6.2 (printed numbering), Lemma 5, p. 94 (Section 4.3, Lemma 4.10 of arXiv:2007.01233v4; the source writes $w \models \psi^{\mathrm{MFL}}_{\mathrm{shadowy}} \wedge \bigwedge_{\lambda \in \Lambda} \mathbf{G}(p_\lambda \leftrightarrow \lambda)$, equivalent by Exercise 4).
