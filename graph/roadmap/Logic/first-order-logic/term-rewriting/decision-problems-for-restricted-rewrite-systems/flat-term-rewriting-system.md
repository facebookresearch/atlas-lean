# Flat term rewriting system

A finite term rewriting system is *flat* when both sides of each of its rules have height at most $1$.

Let $\Sigma$ be a finite signature, a finite set of function symbols each with an arity, those of arity $0$ being the *constants*, and let $X$ be a set of variables; terms of $T(\Sigma, X)$ and [term rewriting systems](../../automated-deduction/term-rewriting-systems.md) over $\Sigma$ are as on that page. The *height* of a term is $0$ if it is a variable or a constant, and $1 + \max_{1 \le i \le m} \mathrm{height}(s_i)$ for a term $f(s_1, \dots, s_m)$ whose symbol $f$ has arity $m \ge 1$. A term is *flat* if its height is at most $1$. A rule $l \to r$ is *flat* if both $l$ and $r$ are flat, and a finite term rewriting system over $\Sigma$ is *flat* if all its rules are.

## Remarks

The source states: "The height of a term $s$ is 0 if $s$ is a variable or a constant, and $1 + \mathrm{Max}_i(\mathrm{height}(s_i))$ if $s = f(s_1, \dots, s_m)$." (p. 3), "It is flat if its height is at most 1." (p. 4), "A rule $l \to r$ is called ground (flat, shallow, linear) if both $l$ and $r$ are." (p. 4), and "A TRS $R$ is called (left-,right-)ground (flat, shallow, linear) if all its rules are." (p. 4). On p. 3 it states: "A signature $\Sigma$ is a (finite) set of function symbols with arity" and "A term rewrite system (TRS) $R$ over $\Sigma$ is a finite set of rewrite rules over $\Sigma$."

## Depends on

- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1–20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF, which is the file of [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3) and carries the journal's page numbers: Section 2, p. 3 (signatures, height of a term and term rewrite systems) and p. 4 (flat terms, rules and systems).
