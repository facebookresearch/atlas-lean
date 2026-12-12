# Operations on context equations are sound

Popping letters out of variables, substituting a constant for a first-order variable, removing a context variable, and compressing the explicit letters turn an unsolvable context equation into an unsolvable one, whatever choices are made.

A nondeterministic procedure on [context equations](equation.md) is sound when, for every choice, an equation that has no [solution](is-solution.md) is turned into an equation that has none; equivalently, whenever the equation it returns has a solution, so has the equation it was given. Let $u = v$ be a context equation over a signature $\Sigma$ with first-order variables $\mathcal{V}$ and context variables $\mathcal{C}$. The following operations, each giving an equation $u' = v'$, are sound.

1. Replace every occurrence of a context variable $X$ by $a^\ell X$, or of a first-order variable $x$ by $a^\ell x$, for a unary letter $a \in \Sigma$ and $\ell \ge 1$, throughout $u = v$.
2. Replace every occurrence of a context variable $X$ by $X\, a^\ell$ for a unary letter $a \in \Sigma$ and $\ell \ge 1$, or by $X\, f(x_1, \dots, x_{i-1}, \Omega, x_{i+1}, \dots, x_m)$ for a letter $f \in \Sigma$ of arity $m \ge 1$, a position $1 \le i \le m$ and first-order variables $x_j$ that do not occur in $u = v$, throughout $u = v$.
3. Replace every occurrence of a first-order variable $x$ by a ground term $t$ over $\Sigma$.
4. Remove a context variable $X$, replacing each subterm $X(s)$ by $s$.
5. Perform on $u = v$, read as the tree with a root $=$ above $u$ and $v$, an $(f, i, a)$ [leaf compression](tree-compression.md) for a letter $f$ of arity $m \ge 1$, a position $1 \le i \le m$ and a constant $a$.
6. Perform on it an $a, b$ [pair compression](tree-compression.md), $\mathrm{PartComp}(\{a\}, \{b\}, \cdot)$, for unary letters $a \neq b$.
7. Perform on it the $a$-maximal [chain compression](tree-compression.md) $\mathrm{ChainComp}(\{a\}, \cdot)$ for a unary letter $a$.

The fresh letters of items 5 to 7 do not occur in $u = v$.

Here $a^\ell X$ turns each subterm $X(s)$ into $a^\ell(X(s))$ and $X a^\ell$ turns it into $X(a^\ell(s))$, and similarly for $x$, as in the [recompression algorithm](context-equation-recompression.md).

## Remarks

The source's claims beyond the statement above. Jeż (arXiv:1310.4367v2, Section 4.1, Lemma 8, proof): "The proof follows a simple principle: if the obtained equation u′ = v′ has a solution S′ then we can define a solution S of the original context equation by reversing the performed operation."

## Depends on

- [Context equations](equation.md)
- [Solutions of a context equation](is-solution.md)
- [Compression of a tree](tree-compression.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Definition 4 and Lemma 8 (Section 4.1), whose cases (1)–(6) are items 1–3 and 5–7 here, in the restricted forms that the source uses; item 4, the removal of a context variable, is a step of the procedures of Lemmas 12 to 14 (Sections 5.1–5.3), which remove context variables and whose soundness the source derives from Lemma 8
