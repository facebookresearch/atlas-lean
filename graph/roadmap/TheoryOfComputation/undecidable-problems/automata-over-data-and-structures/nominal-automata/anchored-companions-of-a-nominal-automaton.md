# Anchored companions of a nominal automaton

Adding two fresh letters and one fresh state per state gives two residual automata; on the old alphabet one accepts the original language and the other every word.

**Construction.** Let $\mathcal{A} = (\Sigma, Q, I, F, \delta)$ be a nondeterministic [nominal automaton](nominal-automata-and-residual-nominal-automata.md) and let

$$\Sigma' = \Sigma \cup \{\underline q \mid q \in Q\} \cup \{\overline q \mid q \in Q\}$$

extend its alphabet by two fresh letters for each state. Two automata over $\Sigma'$ are built from $\mathcal{A}$.

The automaton $\mathcal{A}^{\mathrm{anc}}$ has states $Q \cup \{\underline q \mid q \in Q\}$, initial states $I \cup \{\underline q \mid q \in Q\}$, final states $F$, and transitions $\delta$ together with $(\underline q, \underline q, \underline q)$ and $(\underline q, \overline q, q)$ for each $q \in Q$: each new state is initial, loops on its own letter $\underline q$, and goes to $q$ on the letter $\overline q$.

The automaton $\mathcal{A}^{\top}$ has states $Q \cup \{\underline q \mid q \in Q\} \cup \{\top\}$, initial states $\{\top\} \cup \{\underline q \mid q \in Q\}$ — not those of $\mathcal{A}$ — final states $F \cup \{\top\}$, and the transitions of $\mathcal{A}^{\mathrm{anc}}$ together with $(\top, a, \top)$ for every $a \in \Sigma$. Both constructions are effective.

**Facts.** In both automata each new state $\underline q$ is [anchored](anchors-in-nominal-automata.md) by the word $\underline q$ and each original state $q$ by the word $\overline q$, and in $\mathcal{A}^{\top}$ every letter of $\Sigma$ is a characterising word for $\top$; so both automata are residual. Each state $q$, and each state $\underline q$, accepts the same language in $\mathcal{A}^{\mathrm{anc}}$ as in $\mathcal{A}^{\top}$. Restricted to the original alphabet the two languages are

$$\mathcal{L}(\mathcal{A}^{\mathrm{anc}}) \cap \Sigma^* = \mathcal{L}(\mathcal{A}), \qquad \mathcal{L}(\mathcal{A}^{\top}) \cap \Sigma^* = \Sigma^*.$$

The source writes $\overline q$ as $q$, reusing the state's own name for the second letter.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)
- [Anchors in nominal automata](anchors-in-nominal-automata.md)

## Proof depends on

None.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:[10.46298/lmcs-18(1:29)2022](https://doi.org/10.46298/lmcs-18(1:29)2022); read in arXiv:1910.11666v7, the published LMCS version: Construction 5.2 with the facts (1) to (3) stated after it.
