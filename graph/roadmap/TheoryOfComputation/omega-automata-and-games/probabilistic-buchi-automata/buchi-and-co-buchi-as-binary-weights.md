# Büchi and co-Büchi acceptance as binary weights

Consider a finite probabilistic automaton with a distribution of successors at every state and letter, an initial distribution and a designated state set $F$. Give each outgoing transition from a state in $F$ weight $1$ and each outgoing transition from outside $F$ weight $0$, without changing any probabilities. On a run the limsup of the weights is $1$ exactly for infinitely many visits to $F$; their liminf is $1$ exactly when the run eventually stays in $F$. Otherwise the respective value is $0$.

For every infinite word, the positive limsup value reaches $1$ exactly when its Büchi acceptance probability is positive. The almost-sure liminf value reaches $1$ exactly when its co-Büchi acceptance probability is one. In both comparisons the quantitative threshold is $1$; it is not a threshold imposed on individual transition probabilities.

## Depends on

- [Qualitative Büchi and co-Büchi languages](qualitative-buchi-and-co-buchi-languages.md)
- [Limsup and liminf word values](probabilistic-limsup-and-liminf-values.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen and T. A. Henzinger, [“Probabilistic Weighted Automata”](https://doi.org/10.1007/978-3-642-04081-8_17), CONCUR 2009, §2, “Probabilistic weighted automata” (the Boolean special cases of limsup and liminf), and the remark on state weights as outgoing transition weights.
