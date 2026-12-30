# Congruence for pairs, reflexivity and identity types follows from congruence of application

Consider a deductive system for the [judgments of intensional type theory](intensional-type-theory-judgments-and-rules.md) that has all rules listed there except the congruence rules, in which [weakening](admissibility-of-weakening-in-intensional-type-theory.md) and the substitution of a typed term in a typing judgment, the rule [$\mathsf{Subst}_1$](admissibility-of-substitution-in-intensional-type-theory.md), are admissible, and which has the rule [Π-ELIM-EQ](explicit-congruence-rules.md) for application. It may have other rules. Let $\Gamma\;\mathsf{ctx}$, $\Gamma \vdash A : \mathcal{U}_i$, $\Gamma \vdash a : A$, $\Gamma \vdash a' : A$ and $\Gamma \vdash a \equiv a' : A$ be derivable.

1. If $\Gamma, x:A \vdash B : \mathcal{U}_i$, $\Gamma \vdash b : B[a/x]$, $\Gamma \vdash b' : B[a/x]$ and $\Gamma \vdash b \equiv b' : B[a/x]$ are derivable, then so is $\Gamma \vdash (a, b) \equiv (a', b') : \sum_{(x:A)} B$.
2. $\Gamma \vdash \mathsf{refl}_a \equiv \mathsf{refl}_{a'} : a =_A a$ is derivable.
3. If $\Gamma \vdash A' : \mathcal{U}_i$, $\Gamma \vdash A \equiv A' : \mathcal{U}_i$, $\Gamma \vdash b : A$, $\Gamma \vdash b' : A$ and $\Gamma \vdash b \equiv b' : A$ are derivable, then so is $\Gamma \vdash (a =_A b) \equiv (a' =_{A'} b') : \mathcal{U}_i$.

These are the [congruence rules](explicit-congruence-rules.md) Σ-INTRO-EQ, =-INTRO-EQ and =-FORM-EQ, for formers that bind no variable, with the premises that they have in the list, for a well-formed context $\Gamma$. So such a system needs no separate rules for them beside Π-ELIM-EQ.

## Depends on

- [Raw syntax and capture-avoiding substitution for intensional type theory](intensional-type-theory-syntax-and-substitution.md)
- [Context, typing, and equality judgments for intensional type theory](intensional-type-theory-judgments-and-rules.md), for the rules named
- [Explicit congruence rules for intensional type theory](explicit-congruence-rules.md), for Π-ELIM-EQ and for the rules that are derived
- [Admissibility of weakening in intensional type theory](admissibility-of-weakening-in-intensional-type-theory.md), for the two weakening rules
- [Admissibility of substitution in intensional type theory](admissibility-of-substitution-in-intensional-type-theory.md), for the rule $\mathsf{Subst}_1$

## Proof depends on

- [Substitution of equal terms follows from congruence of application](substitution-of-equal-terms-from-application.md)

## Expansion

- Source check: compare with the remark in Appendix A.2.2 of the book cited below on the local congruence rules and the substitution of equal terms.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://hott.github.io/book/hott-online-82-g578b85c.pdf), first edition (online version `first-edition-82-g578b85c`), Institute for Advanced Study, Princeton, 2013: Appendix A.2.2, p. 435, for the congruence principle, and A.2.5 and A.2.10, pp. 437–439, for the rules of $\Sigma$-types and identity types. The statement is derived here.
