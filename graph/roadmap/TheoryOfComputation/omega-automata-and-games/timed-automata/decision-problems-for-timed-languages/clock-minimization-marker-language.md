# The marker language for clock minimization

Fix $n\ge 2$, a finite alphabet $\Sigma$ with a distinguished letter $a$, and a fresh letter $c\notin\Sigma$. Write $W_\Delta=(\mathbb R_{>0}\times\Delta)^*$ for the finite timed words over an alphabet $\Delta$, in delay notation. Let $L\subseteq W_\Sigma$ be accepted by a timed automaton with at most $n$ clocks. Let $A_n\subseteq W_\Sigma$ consist of words containing only $a$ and having at least $n$ distinct pairs of positions one time unit apart.

Finkel's language $V_n$ over $\Gamma=\Sigma\cup\{c\}$ is the union of three languages:

1. $L\cdot(\mathbb R_{>0}\times\{c\})\cdot W_\Sigma$;
2. the words in $W_\Gamma$ with no occurrence of $c$ or at least two occurrences of $c$;
3. $W_\Sigma\cdot(\mathbb R_{>0}\times\{c\})\cdot A_n$.

Here a marker is a single event $(t,c)$ with positive delay $t$, and the products concatenate sequences of delay-letter pairs. Thus for a word with exactly one marker, either its prefix must belong to $L$ or its suffix must belong to $A_n$.

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Unit-separated pairs in a finite timed word](unit-separated-pairs.md)

## Proof depends on

None.

## Sources

- O. Finkel, [“Undecidable problems about timed automata”](https://doi.org/10.1007/11867340_14), FORMATS 2006, LNCS 4202, pp. 187–199; [author's version](https://arxiv.org/pdf/0712.1363v1), §2 (delays) and §4, proof of Theorem 2 (the three languages $V_{n,1},V_{n,2},V_{n,3}$).
