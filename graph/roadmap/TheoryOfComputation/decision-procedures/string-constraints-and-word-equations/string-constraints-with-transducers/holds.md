# Satisfaction of an atomic relational string constraint

Let $\iota$ assign a word over a
finite alphabet to every variable. It satisfies the atom

- $y = x_1 \cdots x_n$ when $\iota(y) = \iota(x_1) \cdots \iota(x_n)$, which is the empty word if
  $n = 0$;
- $y = w$ when $\iota(y) = w$;
- $R(x, y)$ when $(\iota(x), \iota(y)) \in R$, that is, when some path of transitions of the encoded
  transducer from its initial state to a final state reads words that concatenate to $\iota(x)$ and
  writes words that concatenate to $\iota(y)$.

## Sources

- A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a logic for analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full version arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and Section 3.2 (the problem SATISFIABILITY).
