# The timed language of two events one time unit apart

The timed words in which some two occurrences of one letter are separated by exactly one time unit: a timed regular language whose complement no timed automaton accepts.

**Definition and theorem.** Let $\Sigma$ be a finite alphabet and $a \in \Sigma$. Let $A$ be the set of finite timed words $t_1.a\,t_2.a \cdots t_n.a$ with each $t_i \in \mathbb{R}$ for which there are indices $i < j$ in $[1, n]$ with $t_{i+1} + t_{i+2} + \cdots + t_j = 1$, that is, the timed words over the single letter $a$ in which some pair of occurrences of $a$ is separated by time distance $1$. A one-clock [timed automaton](timed-automata-over-finite-timed-words.md) accepts $A$, while no timed automaton accepts its complement: the complement contains the timed words in which no pair of occurrences of $a$ is separated by exactly one time unit, and since no bound limits the number of occurrences in a unit-duration interval, an automaton for it would need an unbounded number of clocks to keep track of the times of all the occurrences within the past time unit.

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)

## Proof depends on

None.

## Sources

- J. Ouaknine and J. Worrell, "On the language inclusion problem for timed automata: closing a decidability gap", in *19th Annual IEEE Symposium on Logic in Computer Science (LICS 2004)*, pp. 54–63, IEEE, 2004, doi:[10.1109/LICS.2004.1319600](https://doi.org/10.1109/LICS.2004.1319600); read in the authors' copy: Section 3, which gives this automaton and states that its complement would require an unbounded number of clocks, and which attributes the formal proof that it cannot be complemented to P. Herrmann, "Timed automata and recognizability", *Information Processing Letters* 65:313–318, 1998, doi:[10.1016/S0020-0190(98)00020-1](https://doi.org/10.1016/S0020-0190(98)00020-1), not read here.
- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994, doi:[10.1016/0304-3975(94)90010-8](https://doi.org/10.1016/0304-3975(94)90010-8); read in the authors' copy: Example 5.7, page 215, the same language over infinite timed words, whose complement "cannot be characterized using a TBA".
- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in arXiv:0712.1363v1: the proof of its Theorem 1, which uses this language in the finite-word setting.
