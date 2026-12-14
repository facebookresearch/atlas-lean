# RegMonDec and RegInvRel make path feasibility decidable

Path feasibility of a loop-free string program is decidable whenever every assertion is a recognisable relation and every operation pulls regular languages back to recognisable relations, effectively from their descriptions: regular constraints can then be propagated backwards onto the inputs, one assignment at a time.

Let $\Sigma$ be a finite alphabet, $\mathcal G$ a class of string relations over $\Sigma$ that satisfies [RegMonDec](the-condition-regmondec.md), and $\mathcal O$ a class of nondeterministic partial string functions over $\Sigma$ that satisfies [RegInvRel](the-condition-reginvrel.md), the members of both classes given by finite descriptions. Then the [path feasibility problem](symbolic-executions-of-string-programs.md) is decidable for symbolic executions over $\Sigma$ whose assertions use relations of $\mathcal G$ and whose assignments use operations of $\mathcal O$: some algorithm, given such a symbolic execution $S$ with the descriptions of its relations and operations, decides whether $S$ is path-feasible.

## Depends on

- [Symbolic executions of string programs and path feasibility](symbolic-executions-of-string-programs.md)
- [The condition RegMonDec](the-condition-regmondec.md)
- [The condition RegInvRel](the-condition-reginvrel.md)

## Proof depends on

- [Guessing disjuncts of the assertions on the last assigned variable preserves path feasibility](guessing-disjuncts-of-the-assertions-on-the-last-assigned-variable.md)
- [Eliminating the last assignment by a pre-image preserves path feasibility](eliminating-the-last-assignment-by-a-pre-image.md)
- [Path feasibility of a symbolic execution without assignments](path-feasibility-of-a-symbolic-execution-without-assignments.md)
- [The product automaton recognises the intersection](../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-of-regular-languages/the-product-automaton-recognises-the-intersection.md)
- [Emptiness of NFAs is decidable](../encoded-finite-automata/tm2-decidable-language-eq-zero.md)

## Remarks

The source's claims beyond the statement above. Remark 3.7 (Section 3): "Theorem 3.5 gives two semantic conditions which are sufficient to render the path feasibility problem decidable." After Theorem 5.9 (Section 5.2), which the page on [EXPSPACE fragments with replaceAll, reverse and transducers](expspace-fragments-with-replaceall-reverse-and-transducers.md) states as its third item: "We observe that Theorem 5.9 suggests that the two semantic conditions (roughly speaking, being a recognisable relation) is only a sufficient, but not necessary, condition of decidability of path feasibility. This is because length assertions can easily deviate from recognisable relations (for instance $|x_1| = |x_2|$ does not induce a recognisable relation over $\Sigma^*$), but decidability still remains."

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 3 (the conditions RegMonDec and RegInvRel, Theorem 3.5 with its proof, Example 3.6 and Remark 3.7), and the paragraph after Theorem 5.9.
