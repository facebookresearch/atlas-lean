# Anchored companions of a nominal automaton

Adding one letter per state, which leads to that state alone, turns any nondeterministic nominal automaton into residual automata whose languages agree with the original one on the old alphabet.

**Construction.** Let $\mathcal{A} = (\Sigma, Q, I, F, \delta)$ be a nondeterministic [nominal automaton](nominal-automata-and-residual-nominal-automata.md) and let $\Sigma' = \Sigma \cup \{\underline q \mid q \in Q\} \cup \{\overline q \mid q \in Q\}$ extend its alphabet by two fresh letters for each state. Two automata over $\Sigma'$ are built from $\mathcal{A}$: the automaton $\mathcal{A}^{\mathrm{anc}}$, whose states are those of $\mathcal{A}$ together with a state $\underline q$ for each $q$, which is initial and carries the transition $\underline q \xrightarrow{\underline q} q$; and the automaton $\mathcal{A}^{\top}$, which adds to $\mathcal{A}^{\mathrm{anc}}$ one accepting initial state $\top$ with a loop on every letter of $\Sigma$. Both constructions are effective.

**Facts.** Each added state is [anchored](anchors-in-nominal-automata.md) by its own letter, and every letter of $\Sigma$ is a characterising word for $\top$, so both automata are residual. Restricted to the original alphabet their languages are

$$\mathcal{L}(\mathcal{A}^{\mathrm{anc}}) \cap \Sigma^* = \mathcal{L}(\mathcal{A}), \qquad \mathcal{L}(\mathcal{A}^{\top}) \cap \Sigma^* = \Sigma^*.$$

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)
- [Anchors in nominal automata](anchors-in-nominal-automata.md)

## Proof depends on

None.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:[10.46298/lmcs-18(1:29)2022](https://doi.org/10.46298/lmcs-18(1:29)2022); read in arXiv:1910.11666v7 ([arXiv](https://arxiv.org/abs/1910.11666v7)), whose numbering is used and whose published numbering and text were not checked: Construction 5.2 with the facts (1) to (3) stated after it.
