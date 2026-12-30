# Word equations through a fresh variable

Let $x_1, \dots, x_n$ and $y_1, \dots, y_m$ be two
finite lists of string variables, either of which may be empty, let $z$ be a variable that occurs in
neither list, and let $\iota$ assign a word over a finite alphabet to every variable. Then
$\iota(x_1) \cdots \iota(x_n) = \iota(y_1) \cdots \iota(y_m)$ if and only if some assignment that
agrees with $\iota$ on every variable other than $z$ satisfies both atoms $z = x_1 \cdots x_n$ and
$z = y_1 \cdots y_m$.

## Sources

- A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a logic for analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full version arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and Section 3.2 (the problem SATISFIABILITY). The equivalence is formalized here.
