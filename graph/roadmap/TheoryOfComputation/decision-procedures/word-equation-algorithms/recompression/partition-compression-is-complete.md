# Pair compression of a noncrossing partition is sound and complete

Compressing the explicit letters of a context equation for a partition that is noncrossing with respect to a solution compresses that solution in the same way.

Let $u = v$ be a [context equation](equation.md) over a signature $\Sigma$, and $\Gamma_1, \Gamma_2$ disjoint sets of unary letters. Let $S$ be a nonempty [substitution](origin-of-nodes-in-a-substituted-term.md). For unary letters $a \neq b$, an occurrence of the chain $ab$ in $S(u)$ or in $S(v)$ is a node labelled $a$ together with its child labelled $b$. It is explicit when both nodes come from explicit letters, implicit when both come from the same occurrence of a variable, and crossing otherwise. The partition $\Gamma_1, \Gamma_2$ is noncrossing with respect to $S$ when no pair $a \in \Gamma_1$, $b \in \Gamma_2$ has a crossing occurrence. Let $u' = v'$ be the result of $\mathrm{PartComp}(\Gamma_1, \Gamma_2)$ on $u = v$, the [pair compression](tree-compression.md) of the tree of the equation, as in the [recompression algorithm](context-equation-recompression.md).

1. The operation is sound: if $u' = v'$ has a [solution](is-solution.md), then so has $u = v$.
2. If $S$ is a solution of $u = v$ with respect to which $\Gamma_1, \Gamma_2$ is noncrossing, then $u' = v'$ has a solution $S'$ with $S'(u') = \mathrm{PartComp}(\Gamma_1, \Gamma_2, S(u))$ and $S'(v') = \mathrm{PartComp}(\Gamma_1, \Gamma_2, S(v))$, with the same fresh letters in the two compressions.

## Depends on

- [Context equations](equation.md)
- [Origin of the nodes of a substituted term](origin-of-nodes-in-a-substituted-term.md)
- [Compression of a tree](tree-compression.md)
- [Recompression algorithm for context equations](context-equation-recompression.md)
- [Solutions of a context equation](is-solution.md)

## Proof depends on

- [Operations on context equations are sound](context-equation-operations-are-sound.md)

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Definitions 5 and 6 (Section 4.2) and Lemma 9 with its proof; the source defines explicit and implicit occurrences by "the occurrences of both a and b come from" explicit letters or from S(x) (or S(X)), and the same occurrence is read here, as its characterisation of crossing pairs in conditions (CP1)–(CP3) requires
