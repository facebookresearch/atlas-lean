# Cutting prefixes and suffixes leaves no crossing chain

Popping the maximal prefix and suffix chains of letters of $\Gamma_1$ out of the variables of a context equation is sound, and for suitable guesses leaves the solution unchanged while no letter of $\Gamma_1$ has a crossing chain.

Let $u = v$ be a [context equation](equation.md) over a signature $\Sigma$ and $\Gamma_1$ a set of unary letters. Let $u' = v'$ be the result of $\mathrm{CutPrefSuff}(\Gamma_1)$ on $u = v$, as in the [recompression algorithm](context-equation-recompression.md), and call a letter's chain crossing as in [chain compression](chain-compression-is-complete.md).

1. The procedure is sound: if $u' = v'$ has a [solution](is-solution.md), then so has $u = v$.
2. If $u = v$ has a [nonempty solution](is-nonempty.md) $S$, then for the guesses that follow $S$ the equation $u' = v'$ has a solution $S'$ with $S'(u') = S(u)$ and $S'(v') = S(v)$ with respect to which no letter of $\Gamma_1$ has a crossing chain.

## Depends on

- [Context equations](equation.md)
- [Recompression algorithm for context equations](context-equation-recompression.md)
- [Solutions of a context equation](is-solution.md)
- [Nonempty solutions](is-nonempty.md)
- [Chain compression with no crossing chains is sound and complete](chain-compression-is-complete.md)

## Proof depends on

- [Operations on context equations are sound](context-equation-operations-are-sound.md)

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Lemma 13 (Section 5.2); the source omits the proof, which it calls essentially that of Lemma 12, and explains the construction before Algorithm 9
