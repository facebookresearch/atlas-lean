# Substitution of equal terms follows from congruence of application

Consider a deductive system for the [judgments of intensional type theory](intensional-type-theory-judgments-and-rules.md) that has the rules Equivalence, Conversion, U-INTRO, Π-INTRO and Π-COMP and the rule [Π-ELIM-EQ](explicit-congruence-rules.md): from $\Gamma, x:A \vdash B : \mathcal{U}_i$, $\Gamma \vdash f \equiv f' : \prod_{(x:A)} B$ and $\Gamma \vdash a \equiv a' : A$, with the typings of $f$, $f'$, $a$ and $a'$, infer $\Gamma \vdash f(a) \equiv f'(a') : B[a/x]$. It may have other rules, and no other congruence rule is needed.

Suppose that $\Gamma \vdash a : A$, $\Gamma \vdash a' : A$ and $\Gamma \vdash a \equiv a' : A$ are derivable.

1. (Type families) If $(\Gamma, x:A)\;\mathsf{ctx}$ and $\Gamma, x:A \vdash C : \mathcal{U}_i$ are derivable, then so is $\Gamma \vdash C[a/x] \equiv C[a'/x] : \mathcal{U}_i$.
2. (Terms) If moreover $\Gamma, x:A \vdash c : C$ is derivable, then so is $\Gamma \vdash c[a/x] \equiv c[a'/x] : C[a/x]$.

Item 1 does not assume that the type $C$ has a term. Item 2 is the substitution rule $\mathsf{Subst}_3$ for a context that ends with $x:A$, with the typings of $C$, $a$ and $a'$ and the well-formed context among the premises.

## Depends on

- [Raw syntax and capture-avoiding substitution for intensional type theory](intensional-type-theory-syntax-and-substitution.md)
- [Context, typing, and equality judgments for intensional type theory](intensional-type-theory-judgments-and-rules.md), for the rules named
- [Explicit congruence rules for intensional type theory](explicit-congruence-rules.md), for Π-ELIM-EQ

## Proof depends on

None.

## Expansion

- Source check: compare with the remark in Appendix A.2.2 of the book cited below that the local congruence rules together imply $\mathsf{Subst}_2$ and $\mathsf{Subst}_3$.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://hott.github.io/book/hott-online-82-g578b85c.pdf), first edition (online version `first-edition-82-g578b85c`), Institute for Advanced Study, Princeton, 2013: Appendix A.2.2, p. 435, for $\mathsf{Subst}_3$ and the congruence of application, and A.2.4, pp. 436–437, for the rules of $\Pi$-types. The statement in this form is derived here.
