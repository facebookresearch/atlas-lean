# How fast does worst-case binary word separation grow?

For two distinct binary words $x,y$ of length $n\ge 1$, let $\operatorname{sep}(x,y)$ be the least number of states of a complete deterministic finite automaton that accepts $x$ and rejects $y$. Let $S(n)$ be the maximum of this number over such pairs. What is the asymptotic order of $S(n)$ as $n\to\infty$?

## Depends on

- [Separating two words by a finite automaton](separating-two-words-by-a-finite-automaton.md)
- [Worst-case separation of equal-length words](worst-case-separation-of-equal-length-words.md)

## Proof depends on

Not applicable: this is a question.

## Sources

- Z. Chase, [“Separating words and trace reconstruction”](https://doi.org/10.1145/3406325.3451118), STOC 2021, pp. 21–31; [“A new upper bound for separating words”](https://arxiv.org/abs/2007.12097v3), §1 (the function denoted $f(n)$ and the separating words problem).
- E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, [“Remarks on Separating Words”](https://doi.org/10.1007/978-3-642-22600-7_12), DCFS 2011, pp. 147–157; [author version](https://arxiv.org/abs/1103.4513v1), §1 (the equal-length formulation).
- P. Goralčík and V. Koubek, [“On discerning words by automata”](https://doi.org/10.1007/3-540-16761-7_61), ICALP 1986, pp. 116–122, the original problem, as credited in both sources.
- Problem-list reference: [Left to Solve, “Separating words problem”](https://lefttosolve.com/p/wpc-separating-words).
