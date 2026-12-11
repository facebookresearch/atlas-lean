# Clock lower-bound obligation after a rejected prefix

To carry out the nonuniversal case of Finkel's reduction, consider a proposed recognizer with at most $n-1$ clocks, where $n\ge 2$. A timed automaton with at most $n$ clocks accepts a language $L\subseteq W_\Sigma$, where $W_\Sigma=(\mathbb R_{>0}\times\Sigma)^*$, $\Sigma$ is a finite alphabet with a distinguished letter $a$, and $c\notin\Sigma$ is a fresh marker. Fix a rejected finite word $u\in W_\Sigma\setminus L$.

The obligation is to rule out recognition of the following suffix language from the configurations reached after this particular prefix. In Finkel's [marker language $V_n$](clock-minimization-marker-language.md) for $L$, the defining cases give, for every $x\in W_\Sigma$,

$$
u\,(1,c)\,x\in V_n\quad\Longleftrightarrow\quad x\in A_n.
$$

Here $A_n$ consists of the all-$a$ words with at least $n$ distinct pairs of events one time unit apart. The marker occurs one time unit after $u$.

## Depends on

- [The marker language for clock minimization](clock-minimization-marker-language.md)
- [Unit-separated pairs in a finite timed word](unit-separated-pairs.md)
- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)

## Proof depends on

- [The unit-pair language needs exactly n clocks](clocks-for-unit-separated-pairs.md) (the lower bound used in the suffix argument)

## Expansion

Account for every configuration of a proposed recognizer with at most $n-1$ clocks after it reads $u\,(1,c)$. Finkel's second case considers the finite set of reachable control states **together with their clock valuations**. The proof obligation is to exclude recognition of exactly $A_n$ by continuations from that set; the clocks at the marker are those of the run, not newly initialized clocks.

## Sources

- O. Finkel, [“Undecidable problems about timed automata”](https://doi.org/10.1007/11867340_14), FORMATS 2006, LNCS 4202, pp. 187–199; [author's version](https://arxiv.org/pdf/0712.1363v1), §4, proof of Theorem 2, case (2), from the choice of $u\notin L$ through the argument about the global states of the proposed recognizer.
