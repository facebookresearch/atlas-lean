# A logarithmic lower bound for equal-length binary words

Let $S(n)$ be the maximum, over distinct binary words $x,y$ of length $n$, of the least number of states of a complete deterministic finite automaton accepting $x$ and rejecting $y$. Then $S(n)=\Omega(\log n)$: for some constant $c>0$ and every sufficiently large $n$, some such pair requires at least $c\log n$ states.

## Depends on

- [Worst-case separation of equal-length words](worst-case-separation-of-equal-length-words.md)

## Proof depends on

- [An explicit pair of equal-length words that defeats small automata](equal-length-lcm-witnesses.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../../NumberTheory/diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)
- [Words reaching the same DFA state are Nerode equivalent](../myhill-nerode-theorem/nerode-rel-of-eval-eq.md)

## Sources

- Z. Chase, [“Separating words and trace reconstruction”](https://doi.org/10.1145/3406325.3451118), STOC 2021, pp. 21–31; [“A new upper bound for separating words”](https://arxiv.org/abs/2007.12097v3), §1 (the logarithmic lower bound for the equal-length maximum, credited there to Goralčík and Koubek).
- J. M. Robson, [“Separating strings with small automata”](https://gwern.net/doc/cs/algorithm/1989-robson.pdf), *Information Processing Letters* 30 (1989), pp. 209–214, §4 (the logarithmic lower bound).
- E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, [“Remarks on Separating Words”](https://doi.org/10.1007/978-3-642-22600-7_12), DCFS 2011, pp. 147–157; [author version](https://arxiv.org/abs/1103.4513v1), §4, Theorem 1 (an explicit equal-length family).
