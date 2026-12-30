# Encoded word transducer

For alphabets $A$ and $B$, a transducer from words over $A$ to
words over $B$ given by explicit data: a number $n \ge 1$ of states, which are $0, \dots, n - 1$;
one initial state; a finite list of final states; and a finite list of transitions
$(p, (u, v), q)$, which lead from the state $p$ to the state $q$, read the word $u$ over $A$ and
write the word $v$ over $B$. Either word may be empty.

## Sources

- introduced here, as explicit data for the transducers of the string constraints of A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a logic for analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full version arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and Section 3.2 (the problem SATISFIABILITY).
