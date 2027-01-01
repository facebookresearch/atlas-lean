# Satisfiability of array folds logic is PSPACE-complete

Under the syntax and semantics adopted in the cited source, the following decision problem is PSPACE-complete: given an [array folds logic](array-folds-logic-formulas.md) formula whose folds use [array fold programs](array-fold-programs.md) satisfying the stated branch and control-flow requirements, decide whether it is satisfiable.

## Remarks

The source proves the result in three steps. Its small-model property (Section 4, Lemma 1) gives a constant $c$, the same for all formulas, such that a satisfiable formula $\varphi$ has a model in which every integer value, every array length and every array entry is at most $2^{|\varphi|^c}$. For membership (Section 4, proof of Theorem 1), a nondeterministic machine guesses the integer values, which take polynomially many bits, and then guesses the array cells one at a time while it simulates the folds on them, so it never stores an array. For hardness (same proof), the source reduces from the emptiness of the intersection of deterministic finite automata.

## Expansion

This node covers the PSPACE-completeness result and its small-model, membership and hardness routes, following Section 4, Lemma 1 and Theorem 1 of the source. It is held back because the linked formulas page records that the source does not settle out-of-bounds reads and writes for its finite sequences. A good expansion first cites a settled finite-array semantics and a source proving the PSPACE result for that semantics, then restates the theorem without the source-relative qualification and removes the `not_ready` marker.

## Depends on

- [Array folds logic formulas and satisfiability](array-folds-logic-formulas.md)

## Proof depends on

None.

## Sources

- P. Daca, T. A. Henzinger and A. Kupriyanov, "Array Folds Logic", in *Computer Aided Verification (CAV 2016)*, Lecture Notes in Computer Science, Springer, 2016, pp. 230–248, doi:[10.1007/978-3-319-41540-6_13](https://doi.org/10.1007/978-3-319-41540-6_13); arXiv:1603.06850v3, Section 4, Lemma 1 (small-model property) and Theorem 1 with its proof (PSPACE membership and hardness).
