# The anchored companions are residual

If the original alphabet is nonempty, every state of either companion is anchored, and on that alphabet the two accept the original language and every word.

**Facts.** Let $\mathcal{A} = (\Sigma, Q, I, F, \delta)$ be a nondeterministic nominal automaton with $\Sigma \ne \emptyset$ and let $\mathcal{A}^{\mathrm{anc}}$ and $\mathcal{A}^{\top}$ be its [anchored companions](anchored-companions-of-a-nominal-automaton.md).

1. In both automata each new state $\underline q$ is [anchored](anchors-in-nominal-automata.md) by the word $\underline q$ and each original state $q$ by the word $\overline q$; in $\mathcal{A}^{\top}$ every letter of $\Sigma$ is an anchor for $\top$. So both automata are anchored, hence residual. The source states the weaker form, that any symbol of $\Sigma$ is a characterising word for $\top$; the anchor form follows because $\delta(I^{\top}, a) = \{\top\}$ for every $a \in \Sigma$. This needs $\Sigma \ne \emptyset$: over the empty alphabet only the empty word reaches $\top$, and it also reaches every $\underline q$, so $\top$ has no anchor when $Q$ is nonempty.
2. Each state $q$, and each state $\underline q$, accepts the same language in $\mathcal{A}^{\mathrm{anc}}$ as in $\mathcal{A}^{\top}$.
3. Restricted to the original alphabet the two languages are

$$\mathcal{L}(\mathcal{A}^{\mathrm{anc}}) \cap \Sigma^* = \mathcal{L}(\mathcal{A}), \qquad \mathcal{L}(\mathcal{A}^{\top}) \cap \Sigma^* = \Sigma^*.$$

## Depends on

- [Anchored companions of a nominal automaton](anchored-companions-of-a-nominal-automaton.md)
- [Anchors in nominal automata](anchors-in-nominal-automata.md)
- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)

## Proof depends on

None.

## Expansion

A complete expansion states each of the three facts as its own page, each depending on the construction page, with the first also depending on the anchors page.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:[10.46298/lmcs-18(1:29)2022](https://doi.org/10.46298/lmcs-18(1:29)2022); read in [arXiv:1910.11666v7](https://arxiv.org/abs/1910.11666v7), the published LMCS version: the facts (1) to (3) stated after Construction 5.2.
