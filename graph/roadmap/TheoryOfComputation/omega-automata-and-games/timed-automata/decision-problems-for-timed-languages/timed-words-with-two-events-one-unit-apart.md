# The timed language of two events one time unit apart

The timed words in which some two occurrences of one letter are separated by exactly one time unit, and the one-clock automaton that accepts them.

**Definition.** Let $\Sigma$ be a finite alphabet and $a \in \Sigma$. Let $A \subseteq (\mathcal{R} \times \{a\})^\star$, read as a language over $\Sigma$, be the set of finite timed words $t_1.a\,t_2.a \cdots t_n.a$ with each $t_i \in \mathcal{R}$, the positive reals, for which there are indices $i < j$ in $[1, n]$ with $t_{i+1} + t_{i+2} + \cdots + t_j = 1$: the timed words over the single letter $a$ in which some pair of occurrences of $a$ is separated by time distance $1$.

A [timed automaton](timed-automata-over-finite-timed-words.md) with one clock $x$ accepts $A$: it has three states $q_0, q_1, q_2$ with $q_0$ initial and $q_2$ final; from $q_0$ it reads $a$ and stays, or reads $a$, resets $x$ and moves to $q_1$; from $q_1$ it reads $a$ and stays, or reads $a$ under the guard $x = 1$ and moves to $q_2$; and $q_2$ loops on $a$. Over timed words with positive delays this automaton accepts exactly $A$. Read over weakly monotonic words, where delays may be $0$, the same automaton accepts the analogous language, in which the two $a$'s one time unit apart may have further $a$'s at their own timestamps.

## Remarks

The source's claims beyond the statement above. "The timed language $A$ is regular but its complement can not be accepted by any timed automaton because such an automaton should have an unbounded number of clocks to check that no pair of $a$'s is separated by a time distance 1, [AD94]." (Finkel, proof of Theorem 1). Ouaknine and Worrell write of the same automaton, in weakly monotonic time, "any timed automaton capturing the complement of $L(A)$ would require an unbounded number of clocks to keep track of the times of all the $a$'s within the past one time unit", and attribute the formal proof to Herrmann (Section 3, Example 6). Finkel and Alur and Dill give only the unbounded-clocks reason; Ouaknine and Worrell, in weakly monotonic time, attribute a formal proof to Herrmann. None of the cited sources proves it for finite timed words with positive delays.

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)

## Proof depends on

None.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in arXiv:0712.1363v1 ([arXiv](https://arxiv.org/abs/0712.1363v1)), whose published numbering and text were not checked: the proof of Theorem 1, where this language is defined.
- J. Ouaknine and J. Worrell, "On the language inclusion problem for timed automata: closing a decidability gap", in *19th Annual IEEE Symposium on Logic in Computer Science (LICS 2004)*, pp. 54–63, IEEE, 2004, doi:[10.1109/LICS.2004.1319600](https://doi.org/10.1109/LICS.2004.1319600); read in the authors' copy: Section 3, Example 6, which gives the one-clock automaton, in weakly monotonic time.
