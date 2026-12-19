# Positive Büchi and almost-sure co-Büchi are dual on a total automaton

Fix a finite state set $Q$, a finite alphabet $\Sigma$, an initial distribution, and a transition distribution on $Q$ at every state and letter. For an infinite word $w$ let $\mathbb P_w$ be its run measure. For every $F\subseteq Q$,

$$
\mathbb P_w(\text{infinitely many visits to }Q\setminus F)=1-\mathbb P_w(\text{eventually always in }F).
$$

Consequently the positive Büchi language for $Q\setminus F$ is the complement in $\Sigma^\omega$ of the almost-sure co-Büchi language for $F$. This identity changes the acceptance condition and the semantics, but not the transition probabilities.

## Depends on

- [Qualitative Büchi and co-Büchi languages](qualitative-buchi-and-co-buchi-languages.md)

## Proof depends on

- [Complement of “infinitely often”](../b-chi-automata-for-infinitely-often-and-eventual/compl-infinitely-often.md)

## Sources

- C. Baier, M. Größer and N. Bertrand, [“Probabilistic ω-Automata”](https://doi.org/10.1145/2108242.2108243), *J. ACM* 59(1), 2012, proof of Corollary 8.2(b): for the total automaton with trivial observation the input word is the scheduler, and the two event probabilities sum to one.
