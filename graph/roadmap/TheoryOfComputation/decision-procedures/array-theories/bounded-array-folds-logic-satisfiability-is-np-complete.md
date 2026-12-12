# Bounded-fold array folds logic satisfiability is NP-complete

For a fixed natural number $m$, let $m$-AFL be the [array folds logic](array-folds-logic-formulas.md) formulas that contain at most $m$ fold expressions over each array. The satisfiability problem for $m$-AFL is NP-complete.

The bound is per array, and $m$ is fixed rather than part of the input.

## Remarks

The source's claims beyond the statement above. It proves membership by translating the simultaneous folds over each array to an equisatisfiable quantifier-free Presburger formula whose size is polynomial when $m$ is fixed. Hardness already holds for $m=0$, because quantifier-free Presburger formulas are $0$-AFL formulas.

## Depends on

- [Array folds logic formulas and satisfiability](array-folds-logic-formulas.md)

## Proof depends on

None.

## Sources

- P. Daca, T. A. Henzinger and A. Kupriyanov, "Array Folds Logic", in *Computer Aided Verification (CAV 2016)*, Lecture Notes in Computer Science, Springer, 2016, pp. 230–248, doi:[10.1007/978-3-319-41540-6_13](https://doi.org/10.1007/978-3-319-41540-6_13); arXiv:1603.06850v3, Section 5, especially the polynomial-size translation for fixed $m$ and Lemma 2.
