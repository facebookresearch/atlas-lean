# The big-O relation on word weights

Given a non-negative rational weighted automaton $\langle Q,\Sigma,M,F\rangle$ and $s,s'\in Q$, say that *$s$ is big-O of $s'$* if there exists $C>0$ such that

$$
f_s(w)\le C\cdot f_{s'}(w)\qquad\text{for all }w\in\Sigma^*,
$$

where $f_s(w)$ is the weight of $w$ from $s$. The *big-O problem* takes the automaton and the two states as input and asks whether $s$ is big-O of $s'$.

## Depends on

- [Non-negative rational weighted automata and word weights](nonnegative-rational-weighted-automaton.md)

## Sources

- D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, [“The Big-O Problem”](https://arxiv.org/pdf/2007.07694v6), *Logical Methods in Computer Science* 18(1):40 (2022), Definition 2.3 and the preceding paragraph, p. 40:5.
