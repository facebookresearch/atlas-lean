# Universal Kripke structure reduction from satisfiability to model checking

**Lemma.** Let $\Sigma \subseteq \mathrm{AP}$ be a finite set of atomic propositions, and let $\mathcal{K}_\Sigma = (S, I, R, \ell)$ be the finite total [Kripke structure](../../temporal-specification/kripke-structures-with-initial-states.md) with state set $S = 2^\Sigma$, initial states $I = S$, maximal transition relation $R = S \times S$, and identity labelling $\ell(X) = X$ for every $X \subseteq \Sigma$. Then:

1. the set of finite traces of $\mathcal{K}_\Sigma$ is precisely $(2^\Sigma)^+$, the set of all nonempty finite words over $2^\Sigma$;
2. for every $\mathrm{LTL}_{\mathbf{F}}[\mathbf{H}]$ formula $\varphi$ ([LTL with percentage operators](../ltl-with-percentage-operators.md)) whose atomic propositions lie in $\Sigma$, $\varphi$ is satisfiable over nonempty finite words in $(2^{\mathrm{AP}})^+$ if and only if some trace of $\mathcal{K}_\Sigma$ satisfies $\varphi$.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Kripke structures with initial states](../../temporal-specification/kripke-structures-with-initial-states.md)

## Proof depends on

None.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 6.1 (printed numbering), paragraph before Theorem 2, p. 92 (Section 4.2 of arXiv:2007.01233v4).
