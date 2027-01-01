# Atomic relational string constraint

For an alphabet $\alpha$ and a set $V$ of string
variables, one of the atoms

- $y = x_1 \cdots x_n$ for $n \ge 0$ and variables $y, x_1, \dots, x_n$, not necessarily distinct;
- $y = w$ for a variable $y$ and a constant word $w$ over $\alpha$;
- $R(x, y)$ for variables $x$ and $y$, possibly equal, and a relation $R$ between words over
  $\alpha$ given by an encoded transducer.

## Sources

- A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a logic for analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full version arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and Section 3.2 (the problem SATISFIABILITY).
