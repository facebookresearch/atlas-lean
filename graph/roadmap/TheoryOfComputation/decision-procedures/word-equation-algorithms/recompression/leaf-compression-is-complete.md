# Leaf compression with no crossing father-leaf pairs is sound and complete

Compressing the constants of a context equation into their explicit parents compresses a solution in the same way when no father-leaf pair crosses a variable.

Let $u = v$ be a [context equation](equation.md) over a signature $\Sigma$, $\Gamma_{\ge 1}$ a set of letters of arity at least $1$, $\Gamma_0$ a set of constants and $S$ a nonempty [substitution](origin-of-nodes-in-a-substituted-term.md). For a letter $f$ of arity at least $1$ and a constant $a$, an occurrence of the father-leaf pair $(f, a)$ in $S(u)$ or $S(v)$ is a node labelled $f$ with a child labelled $a$, at some position. It is explicit when both nodes come from explicit letters, implicit when both come from the same occurrence of a variable, and crossing otherwise; the pair $(f, a)$ is crossing when some occurrence of it is. Let $u' = v'$ be the result of $\mathrm{LeafComp}(\Gamma_{\ge 1}, \Gamma_0)$ on $u = v$, the [leaf compression](tree-compression.md) of the tree of the equation, as in the [recompression algorithm](context-equation-recompression.md).

1. The operation is sound: if $u' = v'$ has a [solution](is-solution.md), then so has $u = v$.
2. If $S$ is a solution of $u = v$ and no pair $(f, a)$ with $f \in \Gamma_{\ge 1}$ and $a \in \Gamma_0$ is crossing with respect to $S$, then $u' = v'$ has a solution $S'$ with $S'(u') = \mathrm{LeafComp}(\Gamma_{\ge 1}, \Gamma_0, S(u))$ and $S'(v') = \mathrm{LeafComp}(\Gamma_{\ge 1}, \Gamma_0, S(v))$, with the same fresh letters in the compressions.

## Depends on

- [Context equations](equation.md)
- [Origin of the nodes of a substituted term](origin-of-nodes-in-a-substituted-term.md)
- [Compression of a tree](tree-compression.md)
- [Recompression algorithm for context equations](context-equation-recompression.md)
- [Solutions of a context equation](is-solution.md)

## Proof depends on

- [Operations on context equations are sound](context-equation-operations-are-sound.md)

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Definition 8 (Section 4.4) and Lemma 11; the source omits the proof, which it calls essentially the same as that of its Lemma 12
