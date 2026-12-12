# The timed language of two events one time unit apart

The timed words in which some two occurrences of one letter are separated by exactly one time unit: a timed regular language whose complement is not timed regular.

**Definition and theorem.** Let $\Sigma$ be a finite alphabet and $a \in \Sigma$. Let $A$ be the set of timed words $t_1.a\,t_2.a \cdots t_n.a$ with each $t_i \in \mathbb{R}$ for which there are indices $i < j$ in $[1, n]$ with $t_{i+1} + t_{i+2} + \cdots + t_j = 1$, that is, the timed words over the single letter $a$ in which some pair of occurrences of $a$ is separated by time distance $1$. Then $A$ is timed regular, while its complement is accepted by no timed automaton, since such an automaton would need an unbounded number of clocks to check that no pair of occurrences is separated by time distance $1$.

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)

## Proof depends on

None.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in arXiv:0712.1363v1 ([arXiv](https://arxiv.org/abs/0712.1363v1)), whose published numbering and text were not checked: the proof of Theorem 1, which states this language and attributes the non-regularity of its complement to Alur and Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994, doi:[10.1016/0304-3975(94)90010-8](https://doi.org/10.1016/0304-3975(94)90010-8), which was not read here.
