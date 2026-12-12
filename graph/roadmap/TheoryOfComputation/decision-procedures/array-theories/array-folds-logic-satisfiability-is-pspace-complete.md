# Satisfiability of array folds logic is PSPACE-complete

Under the syntax and semantics adopted in the cited source, the following decision problem is PSPACE-complete: given an [array folds logic](array-folds-logic-formulas.md) formula whose folds use [array fold programs](array-fold-programs.md) satisfying the stated branch and control-flow requirements, decide whether it is satisfiable.

## Remarks

The source's claims beyond the statement above. For membership, it translates the folds over each array to reversal-bounded symbolic counter machines and proves an exponential small-model property. A nondeterministic machine can guess each exponentially long array one cell at a time, simulate all its folds and keep the integer variables, fold counters and the current position in polynomial space; nondeterministic polynomial space is PSPACE. For hardness, the source gives a polynomial-time reduction from nonemptiness of the intersection of deterministic finite automata, using one fold per automaton over a shared array.

## Depends on

- [Array folds logic formulas and satisfiability](array-folds-logic-formulas.md)

## Proof depends on

None.

## Sources

- P. Daca, T. A. Henzinger and A. Kupriyanov, "Array Folds Logic", in *Computer Aided Verification (CAV 2016)*, Lecture Notes in Computer Science, Springer, 2016, pp. 230–248, doi:[10.1007/978-3-319-41540-6_13](https://doi.org/10.1007/978-3-319-41540-6_13); arXiv:1603.06850v3, Section 4, Lemma 1 (small-model property) and Theorem 1 with its proof (PSPACE membership and hardness).
