# Right-flat term rewriting system

A finite term rewriting system is *right-flat* when the right-hand side of each of its rules has height at most $1$.

Let $\Sigma$ be a finite signature, a finite set of function symbols each with a nonnegative integer arity, those of arity $0$ being the *constants*, and let $X$ be a set of variables; terms of $T(\Sigma, X)$ and finite [term rewriting systems](../../automated-deduction/term-rewriting-systems.md) over $\Sigma$ are as on that page (the source requires the rule set to be finite, p. 3). A rewrite rule $l \to r$ is *right-flat* if $r$ is a [flat term](flat-term-rewriting-system.md) (height at most $1$), and a finite term rewriting system $R$ over $\Sigma$ is *right-flat* if every rule of $R$ is right-flat (which holds vacuously when $R$ is empty).

## Remarks

Section 2 of the source defines finite signatures with arity and finite term rewrite systems (p. 3), and defines right-flat rules as rules whose right-hand side is flat and right-flat term rewrite systems as systems all of whose rules are right-flat (p. 4).

## Depends on

- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)
- [Flat term rewriting system](flat-term-rewriting-system.md)

## Proof depends on

None.

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1-20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF (identical to [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3), with the journal's page numbers): Section 2, p. 3 (signatures, rewrite rules and finite term rewrite systems) and p. 4 (right-flat rules and right-flat term rewrite systems).
