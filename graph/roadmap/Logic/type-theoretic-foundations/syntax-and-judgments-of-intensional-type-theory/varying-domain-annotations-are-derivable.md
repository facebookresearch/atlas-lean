# Congruence with a varying domain follows from congruence with a fixed domain

Consider a deductive system for the [judgments of intensional type theory](intensional-type-theory-judgments-and-rules.md) that has all rules listed there except the congruence rules, in which [weakening](admissibility-of-weakening-in-intensional-type-theory.md) is admissible, and which has the rule [Π-ELIM-EQ](explicit-congruence-rules.md) and the following three rules with a fixed domain, each with the premise $\Gamma \vdash A : \mathcal{U}_i$. As in the [list of congruence rules](explicit-congruence-rules.md), an equation among the premises stands also for the typings of its two sides, so these are the rules Π-FORM-EQ, Σ-FORM-EQ and Π-INTRO-EQ in the case $A'=A$:

- from $\Gamma, x:A \vdash B \equiv B' : \mathcal{U}_i$ infer $\Gamma \vdash \prod_{(x:A)} B \equiv \prod_{(x:A)} B' : \mathcal{U}_i$;
- from $\Gamma, x:A \vdash B \equiv B' : \mathcal{U}_i$ infer $\Gamma \vdash \sum_{(x:A)} B \equiv \sum_{(x:A)} B' : \mathcal{U}_i$;
- from $\Gamma, x:A \vdash B : \mathcal{U}_i$ and $\Gamma, x:A \vdash b \equiv b' : B$ infer $\Gamma \vdash \lambda(x:A).\, b \equiv \lambda(x:A).\, b' : \prod_{(x:A)} B$.

It may have other rules. Suppose that $\Gamma\;\mathsf{ctx}$, $\Gamma \vdash A : \mathcal{U}_i$, $\Gamma \vdash A' : \mathcal{U}_i$ and $\Gamma \vdash A \equiv A' : \mathcal{U}_i$ are derivable.

1. If $\Gamma, x:A \vdash B : \mathcal{U}_i$, $\Gamma, x:A \vdash B' : \mathcal{U}_i$, $\Gamma, x:A \vdash B \equiv B' : \mathcal{U}_i$ and $\Gamma, x:A' \vdash B' : \mathcal{U}_i$ are derivable, then so are

    $$
    \Gamma \vdash \prod_{(x:A)} B \equiv \prod_{(x:A')} B' : \mathcal{U}_i
    \qquad\text{and}\qquad
    \Gamma \vdash \sum_{(x:A)} B \equiv \sum_{(x:A')} B' : \mathcal{U}_i .
    $$

2. If $\Gamma, x:A \vdash B : \mathcal{U}_i$, $\Gamma, x:A \vdash b : B$, $\Gamma, x:A \vdash b' : B$, $\Gamma, x:A \vdash b \equiv b' : B$, $\Gamma, x:A' \vdash B : \mathcal{U}_i$ and $\Gamma, x:A' \vdash b' : B$ are derivable, then so is

    $$
    \Gamma \vdash \lambda(x:A).\, b \equiv \lambda(x:A').\, b' : \prod_{(x:A)} B .
    $$

These are the rules Π-FORM-EQ, Σ-FORM-EQ and Π-INTRO-EQ of the list, with the premises that they have there, for a well-formed context $\Gamma$. So in such a system these three rules follow from their cases with $A'=A$. Item 2 uses the uniqueness rule Π-UNIQ. Nothing is claimed here for the two annotated eliminators Σ-ELIM-EQ and =-ELIM-EQ.

## Depends on

- [Raw syntax and capture-avoiding substitution for intensional type theory](intensional-type-theory-syntax-and-substitution.md)
- [Context, typing, and equality judgments for intensional type theory](intensional-type-theory-judgments-and-rules.md), for the rules named
- [Explicit congruence rules for intensional type theory](explicit-congruence-rules.md), for Π-ELIM-EQ and for the rules that are derived
- [Admissibility of weakening in intensional type theory](admissibility-of-weakening-in-intensional-type-theory.md), for the two weakening rules

## Proof depends on

- [Substitution of equal terms follows from congruence of application](substitution-of-equal-terms-from-application.md)

## Expansion

- Source check: compare the rules with a fixed domain with the printed rule Π-INTRO-EQ of the book cited below.
- The eliminators of $\Sigma$-types and identity types are not treated here. A good expansion adds a page that derives Σ-ELIM-EQ and =-ELIM-EQ from the versions in which only the expressions under a binder vary, by the same method.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://hott.github.io/book/hott-online-82-g578b85c.pdf), first edition (online version `first-edition-82-g578b85c`), Institute for Advanced Study, Princeton, 2013: Appendix A.2.2, p. 435, for the printed rule Π-INTRO-EQ with one domain, and A.2.4, pp. 436–437, for the rules of $\Pi$-types with the uniqueness rule. The statement is derived here.
