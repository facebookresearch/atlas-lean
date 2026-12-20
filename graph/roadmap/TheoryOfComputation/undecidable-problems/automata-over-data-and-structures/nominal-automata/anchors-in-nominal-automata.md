# Anchors in nominal automata

A word is an anchor for a state when reading it leads to that state and to no other.

**Definition.** Let $\mathcal{A}$ be a [nominal automaton](nominal-automata-and-residual-nominal-automata.md) with set of initial states $I$ and transition relation $\delta$, and let $q$ be a state. A word $w$ is an *anchor* for $q$ if $\delta(I, w) = \{q\}$, that is, reading $w$ from the initial states leads to $q$ and to no other state. A state with an anchor is *anchored*, and an automaton is *anchored* when all of its states are.

A *characterising word* for a state $q$ is a word $w$ with $\mathcal{L}(q) = w^{-1}\mathcal{L}(\mathcal{A})$. Every anchor for $q$ is a characterising word for $q$, and an anchored state satisfies the residuality property, since its language is then the derivative of the automaton's language by its anchor.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)

## Proof depends on

None.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:[10.46298/lmcs-18(1:29)2022](https://doi.org/10.46298/lmcs-18(1:29)2022); read in arXiv:1910.11666v7, the published LMCS version: Section 2, where anchors and anchored automata are defined.
