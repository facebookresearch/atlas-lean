# Popping makes a partition noncrossing

Popping the last letters from $\Gamma_1$ and the first letters from $\Gamma_2$ out of the variables of a context equation is sound, and for suitable guesses leaves the solution unchanged while making the partition noncrossing.

Let $u = v$ be a [context equation](equation.md) over a signature $\Sigma$ and $\Gamma_1, \Gamma_2$ disjoint sets of unary letters. Let $u' = v'$ be the result of $\mathrm{Pop}(\Gamma_1, \Gamma_2)$ on $u = v$, as in the [recompression algorithm](context-equation-recompression.md), and call $\Gamma_1, \Gamma_2$ noncrossing with respect to a substitution as in [pair compression](partition-compression-is-complete.md).

1. The procedure is sound: if $u' = v'$ has a [solution](is-solution.md), then so has $u = v$.
2. If $u = v$ has a [nonempty solution](is-nonempty.md) $S$, then for the guesses that follow $S$ the equation $u' = v'$ has a nonempty solution $S'$ with $S'(u') = S(u)$ and $S'(v') = S(v)$ with respect to which $\Gamma_1, \Gamma_2$ is noncrossing.

## Depends on

- [Context equations](equation.md)
- [Recompression algorithm for context equations](context-equation-recompression.md)
- [Solutions of a context equation](is-solution.md)
- [Nonempty solutions](is-nonempty.md)
- [Pair compression of a noncrossing partition is sound and complete](partition-compression-is-complete.md)

## Proof depends on

- [Operations on context equations are sound](context-equation-operations-are-sound.md)

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Lemma 12 (Section 5.1), whose proof treats the popping down of letters of $\Gamma_1$ and says the popping up of letters of $\Gamma_2$ is dealt with similarly
