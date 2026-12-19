# Shallow term rewriting system

A finite term rewriting system is *shallow* when, in both sides of each of its rules, every variable occurs at depth $0$ or $1$.

Let $\Sigma$ be a finite signature, a finite set of function symbols each with an arity, those of arity $0$ being the *constants*, and let $X$ be a set of variables. Terms of $T(\Sigma, X)$ and [term rewriting systems](../../automated-deduction/term-rewriting-systems.md) over $\Sigma$, sets of rules $l \to r$ between terms of $T(\Sigma, X)$ in which $l$ is not a variable and every variable of $r$ occurs in $l$, are as on that page. The *positions* of a term $t$ are finite sequences of positive integers: a variable has the single position $\lambda$, the empty sequence, and $f(t_1, \dots, t_m)$ has the position $\lambda$ and the positions $i.p$ for $1 \le i \le m$ and $p$ a position of $t_i$. The subterm of $t$ at $\lambda$ is $t$, and the subterm of $f(t_1, \dots, t_m)$ at $i.p$ is the subterm of $t_i$ at $p$; a subterm at position $p$ is at *depth* $|p|$, the length of $p$. A term $t$ is *shallow* if every position of $t$ at which a variable occurs has depth $0$ or $1$. A rule $l \to r$ is *shallow* if both $l$ and $r$ are shallow, and a finite term rewriting system over $\Sigma$ is *shallow* if all its rules are.

## Remarks

The source states: "A term $t$ is called ground if $t$ contains no variables. It is called shallow if all variable positions in $t$ are at depth 0 or 1." (p. 4), "A rule $l \to r$ is called ground (flat, shallow, linear) if both $l$ and $r$ are." (p. 4), and "A TRS $R$ is called (left-,right-)ground (flat, shallow, linear) if all its rules are." (p. 4). On p. 3 it states: "A signature $\Sigma$ is a (finite) set of function symbols with arity", "A position is a sequence of positive integers.", "The depth of an occurrence at position $p$ of a term $t$ in a term $s = s[t]_p$ is $|p|$." and "A term rewrite system (TRS) $R$ over $\Sigma$ is a finite set of rewrite rules over $\Sigma$."

## Depends on

- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1–20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF, which is the file of [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3) and carries the journal's page numbers: Section 2, p. 3 (signatures, terms, positions, depth and term rewrite systems) and p. 4 (shallow terms, rules and systems).
