# Set-constraint system for a clause set

Fix a type $\sigma$ of sorts, a many-sorted first-order signature $L$ over $\sigma$, a family $V = (V_s)_{s \in \sigma}$ of free-variable types, an uninterpreted-symbol partition $U$ of $L$, and a finite list $F = (C_0, \dots, C_{m-1})$ of clauses over $(L, V)$ (each a finite list of signed equalities and predicate applications).

Extend $L$ conservatively to a seeded signature $L^+$ that keeps every original function and relation symbol of $L$ and adds one fresh nullary function symbol at each sort $s \in \sigma$ that has no nullary function symbol in $L$. Write $\mathrm{Ground}(L, s)$ for the type of closed terms of sort $s$ over $L^+$. A *slot* of sort $s$ is either a clause-variable slot $(k, x)$ for a clause index $k \in \{0, \dots, m-1\}$ and variable $x \in V_s$ (corresponding to $S_{k,i}$), or an argument-position slot $p = (h, j)$ of sort $s$ for the $j$-th argument position of a function or relation symbol $h$ of $L$ (corresponding to $A_{h,j}$). A *domain family* $D$ assigns to each sort $s$ and slot $q$ of sort $s$ a set $D(q) \subseteq \mathrm{Ground}(L, s)$, writing $D(p) = A_{h,j}$ when $p = (h, j)$.

A *partial simultaneous grounding* $\rho$ maps each sort $s$ and variable $x \in V_s$ to either a ground term in $\mathrm{Ground}(L, s)$ or nothing. It is *allowed* by $D$ at clause $k$ if $\rho(x) \in D(k, x)$ whenever $\rho(x)$ is defined. A closed term $g \in \mathrm{Ground}(L, s)$ *grounds* a term $t$ under $\rho$ if $g$ is obtained from $t$ by replacing every variable occurrence $x$ in $t$ by $\rho(x)$ (which must be defined, with repeated occurrences of $x$ receiving the same ground term) and lifting every function symbol of $L$ to $L^+$.

Given a seed domain family $\mathrm{seeds}$ and a candidate domain family $D$, $D$ is a *solution* of the set-constraint system $\Delta_F$ with respect to $(U, \mathrm{seeds})$ if:

1. $\mathrm{seeds}(q) \subseteq D(q)$ for every sort $s \in \sigma$ and every slot $q$ of sort $s$;
2. for every clause index $k$, every uninterpreted argument position $p = (h, j)$ of sort $s$, and every variable $x \in V_s$ occurring immediately at position $p$ in $C_k$, $D(k, x) = D(p)$ (the equality constraint $S_{k,i} = A_{h,j}$, with $D(p) = A_{h,j}$);
3. for every clause index $k$, every uninterpreted argument position $p = (h, j)$ of sort $s$, and every function application $t = f(t_1, \dots, t_r)$ of sort $s$ occurring immediately at position $p$ in $C_k$, every ground term $g$ that grounds $t$ under a partial simultaneous grounding $\rho$ allowed by $D$ at clause $k$ lies in $D(p) = A_{h,j}$.

Condition (3) covers both ground and non-ground non-variable arguments at position $p = (h, j)$: when $t = f(t_1, \dots, t_r)$ is ground (including a constant, where $r = 0$, so in $P(c)$ the constant $c$ lies in the argument domain $D(p) = A_{P,1}$ of $P$, not of the nullary $c$), the everywhere-undefined grounding is vacuously allowed and yields $t \in D(p) = A_{h,j}$; when $t$ contains variables $x_1, \dots, x_n$, it yields $t[S_{k,1}, \dots, S_{k,n}] \subseteq D(p) = A_{h,j}$ without requiring variables absent from $t$ to be assigned. Setting $\mathrm{seeds}(q) = \emptyset$ for all $q$ gives the unaugmented system $\Delta_F$. The definition does not require $F$ to be essentially uninterpreted; constraints are collected only from occurrences at uninterpreted positions. If $F$ is empty or has no occurrences at uninterpreted positions, conditions (2) and (3) hold vacuously and any family containing $\mathrm{seeds}$ is a solution.

## Related topics

- [Essentially uninterpreted clause set](essentially-uninterpreted-clause-set.md)
- [Relevant domains of a clause set](relevant-domains.md)
- [Seed exists](../../seed-exists.md)
- [Least Domains solution](../../least-domains-solution.md)
- [Least Domains le](../../least-domains-le.md)

## Sources

- [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability Modulo Theories* (authors' copy, Section 3, the set constraints $\Delta_F$, pp. 4–5)][ge2009complete]. Packaging seed inclusion with the occurrence constraints and extending sorts lacking constants by a fresh nullary symbol are conventions of the formalization.

[ge2009complete]: https://leodemoura.github.io/files/ci.pdf
