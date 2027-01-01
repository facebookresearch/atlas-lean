# Recursive-call bound for deterministic DPLL

For every finite CNF formula $F$, let $n$ be the number of [distinct variables occurring in $F$](../../normal-forms-and-cnf-transformations/conjunctive-normal-form/vars-2.md). The [deterministic DPLL search](dpll.md) on $F$ uses at most $2^{n+1}-1$ calls to its [recursive procedure](decide-with-fuel.md). The input is an ordered list of clauses, each an ordered list of literals with a natural-number variable and a Boolean polarity; variable zero is allowed. Count the root and every visited child once, including base cases. Tests, clause scans and the work of computing restrictions are not charged by this measure.

## Expansion

**Counting calls.** The search has depth at most $n$. A unit step has one child; a split has at most two, since a successful first branch can short-circuit the second. Level $i$ therefore has at most $2^i$ visited calls. Summing from $i=0$ to $n$ gives the bound. When $n=0$ the root is the only call, whether the formula has no clauses or contains an empty clause.

**One possible file encoding.** The theorem is about all CNF lists, not a parser or its running time. To represent such a list in ASCII DIMACS CNF, one convention is to write a natural-number variable $x$ as the positive identifier $x+1$. Positive and negative signed decimal identifiers give the two polarities; `0` terminates each clause. Retain order and repeated literals. The `p cnf` header gives an upper bound on the identifiers and the number of clauses; neither is the parameter $n$. For example, the clause line `-1 -1 0` represents two negative occurrences of variable zero. The call bound counts neither the bytes read nor the bit operations needed to decode or process them.

Statement prerequisites:

- [The DPLL procedure](dpll.md)
- [DPLL with a fuel budget](decide-with-fuel.md)
- [Variables of a CNF formula](../../normal-forms-and-cnf-transformations/conjunctive-normal-form/vars-2.md)

Proof prerequisites:

- [Fuel suffices for deterministic DPLL search](search-depth.md)

## Sources

- University of Freiburg, [*SAT*, Lecture 3](https://cca.informatik.uni-freiburg.de/sat/ss23/03/), DPLL worst-case search as a binary tree of depth equal to the number of variables. The bound above counts tree nodes rather than machine steps.
- [*Satisfiability: Suggested Format*](https://www.cs.ubc.ca/~babic/doc/dimacs_cnf.pdf), revision of May 8, 1993, §2.1, “Problem line” and “The Clauses,” for the optional file encoding. The shift by one is the convention used here to represent natural-number variables.
- [`decideWithFuel`](https://github.com/facebookresearch/atlas-lean/blob/3886b6855080b5e7cd6e20919fa0cb32de8f501e/CSLibExt/Algorithms/SAT/DPLL/Solver.lean#L89-L104), the unit and split recursion clauses.
