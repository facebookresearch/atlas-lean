# Syntax of string constraints with transducers

For an alphabet $\alpha$ and a set $V$ of
string variables, a string constraint is the conjunction of a relational constraint and a regular
constraint. The relational constraint is a finite conjunction, possibly empty, of atoms
$y = x_1 \cdots x_n$, $y = w$ for a constant word $w$, and $R(x, y)$ for a relation $R$ given by an
encoded transducer. The regular constraint is a Boolean combination of atoms $P(x)$ for the language
$P$ of a nondeterministic finite automaton without ε-moves.

## Sources

- A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a logic for analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full version arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and Section 3.2 (the problem SATISFIABILITY).
