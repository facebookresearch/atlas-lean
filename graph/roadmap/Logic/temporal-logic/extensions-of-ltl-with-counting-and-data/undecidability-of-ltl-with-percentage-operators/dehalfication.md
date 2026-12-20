# Dehalfication of past-half LTL formulas

**Definition.** Let $\varphi$ be an $\mathrm{LTL}_{\mathbf{F}}[\mathbf{H}]$ formula ([LTL with percentage operators](../ltl-with-percentage-operators.md)) with no nested $\mathbf{H}$ operators, and let $\Lambda$ be the finite set of all subformulas $\lambda$ such that $\mathbf{H}\,\lambda$ occurs in $\varphi$. Fix pairwise distinct fresh atomic propositions $p_\lambda \in \mathrm{AP}$ (occurring nowhere in $\varphi$) for all $\lambda \in \Lambda$. The *dehalfication* of $\varphi$ with respect to $\{p_\lambda : \lambda \in \Lambda\}$, denoted $\mathsf{dehalf}(\varphi)$, is the $\mathrm{LTL}_{\mathbf{F}}[\mathbf{MF}]$ formula obtained from $\varphi$ by replacing each occurrence of $\mathbf{H}\,\lambda$ with $\mathbf{MF}\,p_\lambda$.

When forming a whole-word sentence from $\varphi$ on a model, $\mathsf{dehalf}(\varphi)$ is paired with the equivalence constraints $\bigwedge_{\lambda \in \Lambda} \mathbf{G}(p_\lambda \leftrightarrow \lambda)$ requiring each fresh proposition $p_\lambda$ to label precisely the positions satisfying $\lambda$.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)

## Proof depends on

None.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 6.2 (printed numbering), paragraph before Lemma 5 and Lemma 5, p. 94 (Section 4.3, before and in Lemma 4.10 of arXiv:2007.01233v4).
