# Derivability from no equations is syntactic equality

Let $\Sigma$ be a signature and $X$ a countably infinite set of variables. For all [terms](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) $s, t \in T_\Sigma(X)$, the equation $s \approx t$ is derivable from the empty set of equations in the [equational calculus](equational-calculus.md), $\emptyset \vdash s \approx t$, if and only if $s$ and $t$ are the same term ($s = t$).

## Remarks

The source's claims beyond the statement above. Ježek denotes this least equational theory of signature $\sigma$ by $\mathbf{id}_\sigma$, notes that it corresponds to the variety of all $\sigma$-algebras and has the one-element base $\langle x, x \rangle$, and contrasts it with the largest equational theory $T_\sigma^2$ of all $\sigma$-equations (Chapter 6, Sections 2 and 3, p. 82). McNulty notes that deductions of length $0$ are permitted from any set of equations, including the empty set (Section 2.2, p. 18).

## Depends on

- [Equational calculus](equational-calculus.md)
- [Terms of a first-order language](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)

## Proof depends on

- [Equational derivability is replacement of equals](equational-derivability-is-replacement-of-equals.md)

## Sources

- J. Ježek, *Universal Algebra*, first edition, April 2008, read in the [open PDF](https://people.math.sc.edu/mcnulty/alglatvar/jezek.pdf): Chapter 6, Section 2, p. 82 (the least equational theory $\mathbf{id}_\sigma$ consists of the equations $\langle u, v \rangle$ with $u = v$), and Section 3, Theorem 3.1, p. 82 (derivations from a set $B$ of equations characterize $B \vdash \langle u, v \rangle$).
- G. F. McNulty, *Equational Logic*, University of South Carolina, Spring 2017, read in the [author's PDF](https://people.math.sc.edu/mcnulty/alglatvar/equationallogic.pdf): Section 2.2, p. 18 (deductions of length $n = 0$ from any set of equations, the empty set included).
