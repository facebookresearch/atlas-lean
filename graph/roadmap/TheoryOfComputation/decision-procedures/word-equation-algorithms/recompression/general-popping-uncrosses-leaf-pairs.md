# General popping leaves no crossing father-leaf pair

Substituting constants for first-order variables and popping the last letters of arity at least $1$ out of context variables, in a context equation, is sound, and for suitable guesses leaves the solution unchanged while no father-leaf pair crosses a variable.

Let $u = v$ be a [context equation](equation.md) over a signature $\Sigma$, $\Gamma_{\ge 1}$ a set of letters of arity at least $1$ and $\Gamma_0$ a set of constants. Let $u' = v'$ be the result of $\mathrm{GenPop}(\Gamma_{\ge 1}, \Gamma_0)$ on $u = v$, as in the [recompression algorithm](context-equation-recompression.md), and call a father-leaf pair crossing as in [leaf compression](leaf-compression-is-complete.md).

1. The procedure is sound: if $u' = v'$ has a [solution](is-solution.md), then so has $u = v$.
2. If $u = v$ has a [nonempty solution](is-nonempty.md) $S$, then for the guesses that follow $S$ the equation $u' = v'$ has a nonempty solution $S'$ with $S'(u') = S(u)$ and $S'(v') = S(v)$ with respect to which no pair $(f, a)$ with $f \in \Gamma_{\ge 1}$ and $a \in \Gamma_0$ is crossing.

## Depends on

- [Context equations](equation.md)
- [Recompression algorithm for context equations](context-equation-recompression.md)
- [Solutions of a context equation](is-solution.md)
- [Nonempty solutions](is-nonempty.md)
- [Leaf compression with no crossing father-leaf pairs is sound and complete](leaf-compression-is-complete.md)

## Proof depends on

- [Operations on context equations are sound](context-equation-operations-are-sound.md)

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Lemma 14 (Section 5.3) with its proof and the discussion of cases (CFL 1)–(CFL 3) before Algorithm 10
