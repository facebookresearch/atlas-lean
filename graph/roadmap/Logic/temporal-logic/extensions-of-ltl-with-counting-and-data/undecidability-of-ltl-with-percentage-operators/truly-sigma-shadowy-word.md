# Truly Σ-shadowy words

Let $\mathit{wht}, \mathit{shdw} \in \mathrm{AP}$ be fixed distinct atomic propositions, let $\Sigma \subseteq \mathrm{AP} \setminus \{\mathit{wht}, \mathit{shdw}\}$ be a finite set of letters, and fix an injective assignment $\sigma \mapsto \tilde\sigma$ of shadow copies $\tilde\sigma \in \mathrm{AP} \setminus (\Sigma \cup \{\mathit{wht}, \mathit{shdw}\})$ for all $\sigma \in \Sigma$.

**Definition.** A [shadowy word](shadowy-word.md) $w$ over $2^{\mathrm{AP}}$ is *truly $\Sigma$-shadowy* (with respect to the chosen shadow copies) if for every letter $\sigma \in \Sigma$:

1. only white (even) positions of $w$ may be labelled with $\sigma$, and only shadow (odd) positions of $w$ may be labelled with $\tilde\sigma$;
2. every white position $p < |w|$ satisfies $w, p \models \sigma \iff w, p + 1 \models \tilde\sigma$.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Shadowy words](shadowy-word.md)

## Proof depends on

None.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 3, Definition 2 and the preceding paragraph, p. 88, with $\tilde\sigma \notin \{\mathit{wht}, \mathit{shdw}\}$ as in Exercise 2, p. 87 (Definition 3.5 of arXiv:2007.01233v4).
