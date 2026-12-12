# Satisfiability of array folds logic is PSPACE-complete

Under the syntax and semantics adopted in the cited source, the following decision problem is PSPACE-complete: given an [array folds logic](array-folds-logic-formulas.md) formula whose folds use [array fold programs](array-fold-programs.md) satisfying the stated branch and control-flow requirements, decide whether it is satisfiable.

## Remarks

The source's claims beyond the statement above. “There exists a constant $c\in\mathbb N$, such that an AFL formula $\varphi$ is satisfiable iff there exists a model $\sigma$ such that a) for each integer variable $x$ in $\varphi$, $\sigma$ maps $x$ to an integer $\le 2^{|\varphi|^c}$, and b) for each array variable in $\varphi$, $\sigma$ maps the variable to a sequence of $\le 2^{|\varphi|^c}$ integers, where each integer is $\le 2^{|\varphi|^c}$” (Section 4, Lemma 1, “Small model property”). “A non-deterministic Turing machine can use a polynomial number of bits to: 1) guess the value of integer variables and store them using $|\varphi|^c$ bits, 2) guess one-by-one the value of at most $2^{|\varphi|^c}$ array cells, and simulate the folds” (Section 4, Theorem 1 proof, “Membership”). “We reduce from the emptiness problem for intersection of deterministic finite automata, which is PSPACE-complete [27]” (Section 4, Theorem 1 proof, “Hardness”).

## Expansion

This node covers the PSPACE-completeness result and its small-model, membership and hardness routes, following Section 4, Lemma 1 and Theorem 1 of the source. It is held back because the linked formulas page records that the source does not settle out-of-bounds reads and writes for its finite sequences. A good expansion first cites a settled finite-array semantics and a source proving the PSPACE result for that semantics, then restates the theorem without the source-relative qualification and removes the `not_ready` marker.

## Depends on

- [Array folds logic formulas and satisfiability](array-folds-logic-formulas.md)

## Proof depends on

None.

## Sources

- P. Daca, T. A. Henzinger and A. Kupriyanov, "Array Folds Logic", in *Computer Aided Verification (CAV 2016)*, Lecture Notes in Computer Science, Springer, 2016, pp. 230–248, doi:[10.1007/978-3-319-41540-6_13](https://doi.org/10.1007/978-3-319-41540-6_13); arXiv:1603.06850v3, Section 4, Lemma 1 (small-model property) and Theorem 1 with its proof (PSPACE membership and hardness).
