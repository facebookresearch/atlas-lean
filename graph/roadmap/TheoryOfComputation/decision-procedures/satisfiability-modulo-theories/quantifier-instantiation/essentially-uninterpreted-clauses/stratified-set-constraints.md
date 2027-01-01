# Stratified set-constraint system

Fix a type $\sigma$ of sorts, a many-sorted first-order signature $L$ over $\sigma$, a family $V = (V_s)_{s \in \sigma}$ of free-variable types, an uninterpreted-symbol partition $U$ of $L$, and a finite list $F = (C_0, \dots, C_{m-1})$ of clauses over $(L, V)$.

The [set-constraint system](set-constraint-system.md) $\Delta_F$ of $F$ with respect to $U$ is *stratified* if there exists a function $\mathrm{level}$ assigning a natural number to every slot of $F$ (both clause-variable slots $(k, x)$ and argument-position slots $p = (h, j)$ with domain $D(p) = A_{h,j}$, across all sorts) such that, for every clause index $k \in \{0, \dots, m-1\}$ and every uninterpreted argument position $p = (h, j)$ of sort $s \in \sigma$:

1. for every variable $x \in V_s$ occurring immediately at position $p$ in $C_k$, $\mathrm{level}(k, x) = \mathrm{level}(p)$ (corresponding to each constraint $S_{k,i} = A_{h,j}$, with $D(p) = A_{h,j}$);
2. for every function application $t = f(t_1, \dots, t_r)$ of sort $s$ occurring immediately at position $p = (h, j)$ in $C_k$, and for every sort $u \in \sigma$ and every variable $x \in V_u$ occurring at any site inside $t$, $\mathrm{level}(p) < \mathrm{level}(k, x)$ (corresponding to each constraint $t[S_{k,1}, \dots, S_{k,n}] \subseteq A_{h,j}$, where $D(p) = A_{h,j}$ is the argument domain of the enclosing symbol $h$, not of $f$).

If a function application occurring at position $p$ is ground (contains no variables), condition (2) imposes no inequality on $\mathrm{level}(p)$. If $F$ is empty or has no occurrences at uninterpreted positions, $\Delta_F$ is trivially stratified (for example by the constant zero function). Stratification depends only on $F$ and $U$, not on a seed choice, and does not require $F$ to be essentially uninterpreted.

## Related topics

- [Set-constraint system for a clause set](set-constraint-system.md)
- [Finite essentially uninterpreted fragment](finite-essentially-uninterpreted-fragment.md)
- [Complete instantiation for essentially uninterpreted formulas](../complete-instantiation-for-essentially-uninterpreted-formulas.md)

## Sources

- [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability Modulo Theories* (authors' copy, Section 3, definition of a stratified system $\Delta_F$, p. 6)][ge2009complete].

[ge2009complete]: https://leodemoura.github.io/files/ci.pdf
