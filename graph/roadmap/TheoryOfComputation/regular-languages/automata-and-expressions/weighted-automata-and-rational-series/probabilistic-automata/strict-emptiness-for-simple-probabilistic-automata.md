# Strict emptiness at one half is undecidable for simple probabilistic automata

A [probabilistic automaton](../probabilistic-automata-and-cut-point-languages.md) on finite words is *simple* if every transition probability is $0$, $1/2$, or $1$. Thus each state and input letter determine either one successor with probability one or two successors with probability $1/2$ each.

Given such an automaton $\mathcal A$, with a finite alphabet $A$, a finite state set, an initial state $q_0$ and a set $F$ of accepting states, no algorithm decides whether there exists a word $w\in A^*$ with

$$
P_{\mathcal A}(w)>\tfrac12.
$$

Here $P_{\mathcal A}(w)$ is the probability of being in $F$ after reading $w$ from $q_0$. The cut-point is fixed, not part of the input; a word accepted with probability exactly $1/2$ is not a witness. For the empty word the probability is one if $q_0\in F$ and zero otherwise.

## Depends on

- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable over the binary alphabet](../../../../undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)
- [Decidability transfers along mapping reductions](../../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Hugo Gimbert and Youssouf Oualhadj, [“Probabilistic Automata on Finite Words: Decidable and Undecidable Problems”](https://doi.org/10.1007/978-3-642-14162-1_44), *ICALP 2010*, Part II, LNCS 6199, pp. 527–538. In the [authors' full text, version 2](https://hal.science/hal-00456538v2/file/paper.pdf), §1, Definition 1 gives the acceptance probability. Section 2.1, Definition 2 specifies simplicity; Theorem 1 gives the strict case at cut-point $1/2$. Its proof uses Bertoni's equality problem (Proposition 1, by reduction from Post correspondence) and the reduction from equality to strict emptiness (Proposition 2).
