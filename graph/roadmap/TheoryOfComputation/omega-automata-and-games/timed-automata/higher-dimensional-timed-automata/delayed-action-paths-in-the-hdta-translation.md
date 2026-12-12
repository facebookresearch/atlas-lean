# Delayed single-action paths in the HDTA translation

Let $A$ be a timed automaton over $\Sigma$, let $a\in\Sigma$, and let $d,d'\geq 0$. Some path in $A$ has label $d\,a\,d'$ if and only if some path in $H(A)$ has interval delay word

$$
d\,S_a\,0\,T_a\,d'.
$$

Here $S_a$ starts one event and $T_a$ terminates it. These paths need not be accepting. The start and termination correspond to the action move; delays at its source and target evolve as in $A$, and no positive time elapses in the intervening edge cell.

## Depends on

- [Translation of a timed automaton to an HDTA](translation-of-a-timed-automaton-to-an-hdta.md)
- [Encoding delay words as interval delay words](encoding-delay-words-as-interval-delay-words.md)

## Proof depends on

- [Action moves in the HDTA translation](action-moves-in-the-hdta-translation.md)

## Sources

- A. Amrane, H. Bazille, E. Clement, U. Fahrenberg and P. Schlehuber-Caissier, [“Higher-Dimensional Timed Automata for Real-Time Concurrency”](https://doi.org/10.1007/978-3-032-16855-9_4), in *Design and Verification of Cyber-Physical Systems: From Theory to Applications*, LNCS 16060, pp. 66–100 (2026); [arXiv:2401.17444v4](https://arxiv.org/abs/2401.17444v4), §8, Lemma 54 and its proof using Lemma 53.
