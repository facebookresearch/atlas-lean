# Equality of types lifts to the next universe

Consider a deductive system for the [judgments of intensional type theory](intensional-type-theory-judgments-and-rules.md) that has the context rules, the rules Vble, Equivalence, Conversion, U-INTRO, U-CUMUL, Π-INTRO and Π-COMP and the congruence rule [Π-ELIM-EQ](explicit-congruence-rules.md) for application. It may have other rules.

If $\Gamma\;\mathsf{ctx}$, $\Gamma \vdash A : \mathcal{U}_i$, $\Gamma \vdash B : \mathcal{U}_i$ and $\Gamma \vdash A \equiv B : \mathcal{U}_i$ are derivable, then $\Gamma \vdash A \equiv B : \mathcal{U}_{i+1}$ is derivable, and hence $\Gamma \vdash A \equiv B : \mathcal{U}_j$ for every $j\ge i$.

So the cumulativity rule for typing, U-CUMUL, gives the cumulativity of judgmental equality, and no separate rule for it has to be postulated.

## Depends on

- [Raw syntax and capture-avoiding substitution for intensional type theory](intensional-type-theory-syntax-and-substitution.md)
- [Context, typing, and equality judgments for intensional type theory](intensional-type-theory-judgments-and-rules.md), for the rules named
- [Explicit congruence rules for intensional type theory](explicit-congruence-rules.md), for Π-ELIM-EQ

## Proof depends on

- [Substitution of equal terms follows from congruence of application](substitution-of-equal-terms-from-application.md), its part on type families

## Expansion

- Source check: look for this derivation in the literature on cumulative universes à la Russell.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://hott.github.io/book/hott-online-82-g578b85c.pdf), first edition (online version `first-edition-82-g578b85c`), Institute for Advanced Study, Princeton, 2013: Appendix A.2.3, p. 436, for U-INTRO and U-CUMUL; no rule for the cumulativity of equality is printed there. The statement is derived here.
