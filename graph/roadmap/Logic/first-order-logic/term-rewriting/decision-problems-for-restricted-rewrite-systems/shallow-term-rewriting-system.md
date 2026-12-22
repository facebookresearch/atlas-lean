# Shallow term rewriting system

A finite term rewriting system is *shallow* when, in both sides of each of its rules, every variable occurs at depth $0$ or $1$.

Let $\Sigma$ be a finite signature, a finite set of function symbols each with an arity, those of arity $0$ being the *constants*, and let $X$ be a set of variables. Terms of $T(\Sigma, X)$ and [term rewriting systems](../../automated-deduction/term-rewriting-systems.md) over $\Sigma$, sets of rules $l \to r$ between terms of $T(\Sigma, X)$ in which $l$ is not a variable and every variable of $r$ occurs in $l$, are as on that page. The *positions* of a term $t$ are finite sequences of positive integers: a variable has the single position $\lambda$, the empty sequence, and $f(t_1, \dots, t_m)$ has the position $\lambda$ and the positions $i.p$ for $1 \le i \le m$ and $p$ a position of $t_i$. The subterm of $t$ at $\lambda$ is $t$, and the subterm of $f(t_1, \dots, t_m)$ at $i.p$ is the subterm of $t_i$ at $p$; a subterm at position $p$ is at *depth* $|p|$, the length of $p$. A term $t$ is *shallow* if every position of $t$ at which a variable occurs has depth $0$ or $1$. A rule $l \to r$ is *shallow* if both $l$ and $r$ are shallow, and a finite term rewriting system over $\Sigma$ is *shallow* if all its rules are.

## Depends on

- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1–20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF, which is the file of [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3) and carries the journal's page numbers: Section 2, p. 3 (signatures, terms, positions, depth and term rewrite systems) and p. 4 (shallow terms, rules and systems).
- G. Godoy, R. Nieuwenhuis and A. Tiwari, "Classes of Term Rewrite Systems with Polynomial Confluence Problems", *ACM Transactions on Computational Logic* 5(2), 2004, pp. 321–331, <https://doi.org/10.1145/976706.976712>: Section 2 (signature, terms, positions and subterms, term rewrite systems as finite sets of rules) and Definitions 1–2 (shallow terms and shallow term rewrite systems), numbered as in the authors' submitted version.
- G. Godoy and A. Tiwari, "Confluence of Shallow Right-Linear Rewrite Systems", Computer Science Logic (CSL 2005), Oxford, 2005: Section 2 (the depth of a position is its length; shallow terms).
