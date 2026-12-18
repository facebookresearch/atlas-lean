# Equicardinality of past occurrences on truly Σ-shadowy words

**Lemma.** Let $\mathit{wht}, \mathit{shdw} \in \mathrm{AP}$ be distinct atomic propositions, let $\Sigma \subseteq \mathrm{AP} \setminus \{\mathit{wht}, \mathit{shdw}\}$ be a finite set with injective shadow copies $\tilde\sigma \in \mathrm{AP} \setminus (\Sigma \cup \{\mathit{wht}, \mathit{shdw}\})$ for $\sigma \in \Sigma$, and let $\alpha, \beta \in \Sigma$ with $\alpha \ne \beta$. In $\mathrm{LTL}_{\mathbf{F}}[\mathbf{H}]$ ([LTL with percentage operators](../ltl-with-percentage-operators.md)), the formula

$$
\psi_{\#\alpha = \#\beta} := \mathbf{H}\bigl([\mathit{wht} \wedge \alpha] \vee [\mathit{shdw} \wedge \neg\tilde\beta]\bigr)
$$

satisfies the following equivalence for every [truly $\Sigma$-shadowy word](truly-sigma-shadowy-word.md) $w$ and every white (even) position $p < |w|$:

$$
w, p \models \psi_{\#\alpha = \#\beta} \iff \#_{\mathit{wht} \wedge \alpha}(p) = \#_{\mathit{wht} \wedge \beta}(p),
$$

where $\#_\varphi(p) = |\{j < p : w, j \models \varphi\}|$.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Truly Σ-shadowy words](truly-sigma-shadowy-word.md)

## Proof depends on

None.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 3, Exercise 3, pp. 88–89 (Exercise 3.7 and its proof in Section 3 of arXiv:2007.01233v4).
