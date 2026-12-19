# Anchored companions of a nominal automaton

Adding two fresh letters per state, one fresh state per state and, in the second automaton, a further accepting state, gives two automata over an extended alphabet.

**Construction.** Let $\mathcal{A} = (\Sigma, Q, I, F, \delta)$ be a nondeterministic [nominal automaton](nominal-automata-and-residual-nominal-automata.md) and let

$$\Sigma' = \Sigma \cup \{\underline q \mid q \in Q\} \cup \{\overline q \mid q \in Q\}$$

extend its alphabet by two fresh letters for each state. Two automata over $\Sigma'$ are built from $\mathcal{A}$.

The automaton $\mathcal{A}^{\mathrm{anc}}$ has states $Q \cup \{\underline q \mid q \in Q\}$, initial states $I \cup \{\underline q \mid q \in Q\}$, final states $F$, and transitions $\delta$ together with $(\underline q, \underline q, \underline q)$ and $(\underline q, \overline q, q)$ for each $q \in Q$: each new state is initial, loops on its own letter $\underline q$, and goes to $q$ on the letter $\overline q$.

The automaton $\mathcal{A}^{\top}$ has states $Q \cup \{\underline q \mid q \in Q\} \cup \{\top\}$, initial states $\{\top\} \cup \{\underline q \mid q \in Q\}$ — not those of $\mathcal{A}$ — final states $F \cup \{\top\}$, and the transitions of $\mathcal{A}^{\mathrm{anc}}$ together with $(\top, a, \top)$ for every $a \in \Sigma$. Both constructions are effective.

The source writes $\overline q$ as $q$, reusing the state's own name for the second letter.

Each new state $\underline q$ is a copy of $q$ and so has the same support. Every $\underline q$ is initial in both automata, so neither is [non-guessing](nominal-automata-and-residual-nominal-automata.md) unless every state of $\mathcal{A}$ is equivariant.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)

## Proof depends on

None.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:[10.46298/lmcs-18(1:29)2022](https://doi.org/10.46298/lmcs-18(1:29)2022); read in [arXiv:1910.11666v7](https://arxiv.org/abs/1910.11666v7), the published LMCS version: Construction 5.2.
