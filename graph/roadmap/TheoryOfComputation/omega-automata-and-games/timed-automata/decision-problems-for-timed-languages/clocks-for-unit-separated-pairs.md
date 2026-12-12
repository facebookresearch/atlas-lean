# The unit-pair language needs exactly n clocks

Fix an integer $n\ge 2$ and a distinguished letter $a$ of a finite alphabet $\Sigma$. Let $A_n$ be the language of finite words with strictly positive delays, all letters equal to $a$, and at least $n$ distinct pairs of event positions exactly one time unit apart. A timed automaton with $n$ clocks accepts $A_n$, and no timed automaton with fewer than $n$ clocks accepts $A_n$.

The automata here may be nondeterministic. They start their clocks at zero, read one letter per transition, use diagonal-free clock guards, and accept by final states.

## Depends on

- [Unit-separated pairs in a finite timed word](unit-separated-pairs.md)
- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)

## Proof depends on

None.

## Expansion

A proof of the exact bound has two parts: recognition of $A_n$ using $n$ clocks, and the clock lower bound for this particular language. The lower bound is about recognition from the usual initial states, not about the configurations reached after a prescribed prefix of another language.

## Sources

- O. Finkel, [“Undecidable problems about timed automata”](https://doi.org/10.1007/11867340_14), FORMATS 2006, LNCS 4202, pp. 187–199; [author's version](https://arxiv.org/pdf/0712.1363v1), §4, proof of Theorem 2: the opening paragraph gives the lower bound and cites T. A. Henzinger, P. W. Kopke and H. Wong-Toi, [“The expressive power of clocks”](https://doi.org/10.1007/3-540-60084-1_93), ICALP 1995. The paragraph following the definition of $V_{n,3}$ uses the $n$-clock upper bound for $A_n$.
