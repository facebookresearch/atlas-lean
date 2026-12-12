# Invariants of the recompression algorithm for context equations

The recompression algorithm for context equations is sound, and for suitable guesses it keeps the stored equation of size $O(nk)$, shrinks the least nonempty solution by a quarter in each phase, uses $O(k^2 n^2)$ further bits and never increases the maximal arity.

Let $\Sigma$ be a finite ranked signature with maximal arity $k \ge 1$ and a letter of each arity $0, \dots, k$, and let $n$ be the size of the input [context equation](equation.md). Run the [recompression algorithm](context-equation-recompression.md) on it.

1. (Soundness) If some run answers YES, the input equation has a [solution](is-solution.md).

If the input equation is solvable, then for appropriate guesses the following hold.

2. (Size) The stored equation has size $O(nk)$, with at most $n$ occurrences of context variables and at most $kn$ occurrences of first-order variables.
3. (Phases) If at the beginning of a phase the stored equation has a [nonempty solution](is-nonempty.md), and $N$ is the least size of a nonempty solution, then at the end of the phase the stored equation has a nonempty solution of size at most $3N/4$.
4. (Memory) For appropriate guesses that follow, in each phase, a solution of the stored equation $u = v$ whose unary chains $a^m$ in the values of variables satisfy the bound $m \le 2^{c(|u| + |v|)}$ of the [exponent of periodicity](context-equation-exponent-of-periodicity.md), the memory used in addition to the stored equation is $O(k^2 n^2)$ bits.
5. (Arity) The maximal arity of the letters of the stored equation does not increase.

## Remarks

The source's claims beyond the statement above. Jeż (arXiv:1310.4367v2, Section 6.1.2, proof of Lemma 15): "storing an equation of length O(nk) uses O(nk log(nk)) bits." Jeż (Section 6.1.2, proof of Lemma 15) also: "Without loss of generality we can focus on size-minimal solutions", which is the step that lets Lemma 5 bound the stored exponents.

## Depends on

- [Context equations](equation.md)
- [Solutions of a context equation](is-solution.md)
- [Nonempty solutions](is-nonempty.md)
- [Recompression algorithm for context equations](context-equation-recompression.md)
- [Exponent of periodicity bound for context equations](context-equation-exponent-of-periodicity.md)

## Proof depends on

- [The first subphase shrinks a minimal nonempty solution by a quarter](first-subphase-shrinks-solutions.md)
- [The recompression algorithm keeps few first-order variables](variable-occurrences-are-bounded.md)
- [The second subphase keeps the equation small and the solution no larger](second-subphase-bounds-the-equation.md)
- [A round of compression shrinks a tree by a quarter](compression-round-shrinks-trees.md)
- [Operations on context equations are sound](context-equation-operations-are-sound.md)

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Lemma 15 and its proof (Section 6.1); the memory bound counts, besides the equation, the exponents of the popped chains, each of $O(kn)$ bits by Lemma 5 for size-minimal solutions, for at most $n$ context variables and $kn$ first-order variables, as its proof does; the source states conditions (1)–(4) of Lemma 15 for some nondeterministic choices, and condition (2) for "the size-minimal solution". The page follows the source's convention in Section 3.1, "we are interested only in non-empty solutions", and reads solution as nonempty solution in item 3; item 4 applies the exponent bound to the solution that the guesses follow, which is the step that the source's sentence "Without loss of generality we can focus on size-minimal solutions" takes, and the page does not claim that the bound holds for every size-minimal solution
