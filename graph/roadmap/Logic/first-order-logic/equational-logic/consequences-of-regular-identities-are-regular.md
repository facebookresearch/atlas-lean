# Consequences of regular equations are regular

Let $\Sigma$ be a signature and $X$ a set of variables. For a [term](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) $t \in T_\Sigma(X)$, write $S(t) \subseteq X$ for the finite set of variables occurring in $t$. Call an equation $s \approx t$ between terms of $T_\Sigma(X)$ *regular* when $S(s) = S(t)$ (the same set of variables occurs in $s$ and in $t$, regardless of multiplicity; for example, $f(x, x) \approx x$ is regular though not balanced). If $E$ is a set of regular equations over $T_\Sigma(X)$ and $E \vdash s \approx t$ in the [equational calculus](equational-calculus.md), then $s \approx t$ is regular ($S(s) = S(t)$).

## Remarks

The source's claims beyond the statement above. Ježek states that the set of all regular equations of a signature $\sigma$ is an equational theory (the largest regular equational theory), and that in the signature of groupoids it is based on associativity, commutativity and idempotence (Chapter 6, Section 8, p. 87).

## Depends on

- [Equational calculus](equational-calculus.md)
- [Terms of a first-order language](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)

## Proof depends on

None.

## Sources

- J. Ježek, *Universal Algebra*, first edition, April 2008, read in the [open PDF](https://people.math.sc.edu/mcnulty/alglatvar/jezek.pdf): Chapter 6, Section 1, p. 79 (support $S(t)$ of variables occurring in a term), Section 3, Theorem 3.1, p. 82 (consequences $B \vdash \langle u, v \rangle$ as the least equational theory $\mathrm{Eq}(B)$), and Section 8 ("Regular equations"), p. 87 (an equation $\langle u, v \rangle$ is regular if $S(u) = S(v)$, and the set of all regular equations is an equational theory).
