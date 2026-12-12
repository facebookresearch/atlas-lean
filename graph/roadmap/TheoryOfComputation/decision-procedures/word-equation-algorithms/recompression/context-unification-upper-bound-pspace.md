# Context unification is in PSPACE

For a fixed finite signature containing a constant and a symbol of positive arity, satisfiability of context equations is decidable in polynomial space.

Let $\Sigma$ be a finite ranked signature that contains a constant and has maximal arity $k \ge 1$. Context unification over $\Sigma$, the problem of deciding whether a context equation over $\Sigma$ has a solution (see [context unification](context-unification.md)), is decided in polynomial space, that is, belongs to [PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md). The proof runs the [recompression algorithm](context-equation-recompression.md) over a signature that has a letter of each arity $0, \dots, k$; for an equation of size $n$ it uses space $O(n^2 k^2)$ nondeterministically, and [Savitch's theorem](../../../complexity-classes/savitch.md) makes the procedure deterministic.

## Remarks

The source's claims beyond the statement above. Jeż (STACS 2017, LIPIcs 66, Article 2, Section 2, last paragraph): "the satisfiability of context unification is in PSPACE [4]; the lower bound is NP, as for words’ case."

## Depends on

- [Context unification](context-unification.md)
- [Polynomial space for decision problems](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Recompression accepts a solvable context equation in logarithmically many phases](recompression-accepts-solvable-context-equations.md)
- [Invariants of the recompression algorithm for context equations](context-recompression-invariants.md)
- [Solutions over an extended signature give solutions over the signature](context-equation-extended-signature.md)
- [Savitch's theorem: NPSPACE = PSPACE](../../../complexity-classes/savitch.md)

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Corollary 1 (Section 6) with its proof, and Lemma 4 (Section 3.1) for passing to a signature with a letter of each arity; the source assumes that the signature is finite (abstract); the bound $O(n^2 k^2)$ on the memory rests, in the source, on its Lemma 5 for size-minimal solutions, as the [exponent of periodicity page](context-equation-exponent-of-periodicity.md) and the [invariants](context-recompression-invariants.md) say
- Artur Jeż, "Recompression: New Approach to Word Equations and Context Unification (Invited Talk)", STACS 2017, LIPIcs 66, Article 2 (2017), https://doi.org/10.4230/LIPIcs.STACS.2017.2, Section 2 ("Context unification"), last paragraph, which records the PSPACE upper bound [4] and the NP lower bound
