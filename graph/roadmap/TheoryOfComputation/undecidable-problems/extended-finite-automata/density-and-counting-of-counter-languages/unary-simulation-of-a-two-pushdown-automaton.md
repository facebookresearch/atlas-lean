# A unary nondeterministic two-pushdown automaton that counts the moves of a deterministic one

Guessing the input of a real-time deterministic two-pushdown automaton while reading one letter per move turns it into a unary nondeterministic one whose language is empty or cofinite.

**Construction.** Let $M_1$ be a one-way real-time deterministic two-pushdown automaton with both stores $1$-reversal-bounded, in the sense of [real-time deterministic two-pushdown automata with one reversal each](real-time-deterministic-two-pushdown-automata.md), and let $q_h$ be a state of $M_1$. There is a one-way real-time *nondeterministic* automaton $M$ with two $1$-reversal-bounded pushdowns over the one-letter alphabet $\{a\}$ which simulates $M_1$, reading one letter $a$ at each move of $M_1$ while guessing the input of $M_1$ symbol by symbol, and which accepts $a^{k+i}$ for every $i \ge 0$ whenever the simulation reaches $q_h$ after $k$ moves.

So $L(M)$ is empty when no input drives $M_1$ into $q_h$, and $\mathrm{inf}(L(M)) = a^*$ otherwise.

## Depends on

- [Real-time deterministic two-pushdown automata with one reversal each](real-time-deterministic-two-pushdown-automata.md)
- [Pushdown automaton](../../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata/pda.md)
- [Is Reversal Bounded](is-reversal-bounded.md)

## Proof depends on

None.

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23:189–199, 2018, doi:[10.25596/jalc-2018-189](https://doi.org/10.25596/jalc-2018-189); read in arXiv:1903.03018v1 ([arXiv](https://arxiv.org/abs/1903.03018v1)), whose numbering is used and whose published numbering and text were not checked: the proof of Proposition 11.
