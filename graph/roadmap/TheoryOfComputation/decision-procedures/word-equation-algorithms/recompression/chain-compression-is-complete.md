# Chain compression with no crossing chains is sound and complete

Compressing the maximal chains of explicit letters of a context equation compresses a solution in the same way when no unary letter has a chain crossing a variable.

Let $u = v$ be a [context equation](equation.md) over a signature $\Sigma$, $\Gamma$ a set of unary letters and $S$ a nonempty [substitution](origin-of-nodes-in-a-substituted-term.md). For a unary letter $a$, an $a$-maximal chain of nodes in $S(u)$ or $S(v)$ is explicit when all its nodes come from explicit letters, implicit when all its nodes come from the same occurrence of a variable, and crossing otherwise; the letter $a$ has a crossing chain when some $a$-maximal chain is crossing. Let $u' = v'$ be the result of $\mathrm{ChainComp}(\Gamma)$ on $u = v$, the [chain compression](tree-compression.md) of the tree of the equation, as in the [recompression algorithm](context-equation-recompression.md).

1. The operation is sound: if $u' = v'$ has a [solution](is-solution.md), then so has $u = v$.
2. If $S$ is a solution of $u = v$ and no letter of $\Gamma$ has a crossing chain with respect to $S$, then $u' = v'$ has a solution $S'$ with $S'(u') = \mathrm{ChainComp}(\Gamma, S(u))$ and $S'(v') = \mathrm{ChainComp}(\Gamma, S(v))$, with the same fresh letters in the compressions.

## Depends on

- [Context equations](equation.md)
- [Origin of the nodes of a substituted term](origin-of-nodes-in-a-substituted-term.md)
- [Compression of a tree](tree-compression.md)
- [Recompression algorithm for context equations](context-equation-recompression.md)
- [Solutions of a context equation](is-solution.md)

## Proof depends on

- [Operations on context equations are sound](context-equation-operations-are-sound.md)

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Definition 7 (Section 4.3) and Lemma 10; the source omits the proof, which it calls essentially the same as that of its Lemma 12
