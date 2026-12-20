# Admissibility of substitution in intensional type theory

In the deductive system of [context, typing, and equality judgments for intensional type theory](intensional-type-theory-judgments-and-rules.md), over the [raw syntax and capture-avoiding substitution](intensional-type-theory-syntax-and-substitution.md), the three substitution rules of Appendix A.2.2 (p. 435) are admissible: for any contexts $\Gamma$ and $\Delta$, variable $x$ (with the variables of $\Gamma$, $x$, and $\Delta$ distinct as required of contexts, Appendix A.2.1, p. 434), and expressions $A, B, C, a, b, c$,

- (Subst₁) if $\Gamma \vdash a : A$ and $\Gamma, x:A, \Delta \vdash b : B$ are derivable, then $\Gamma, \Delta[a/x] \vdash b[a/x] : B[a/x]$ is derivable;
- (Subst₂) if $\Gamma \vdash a : A$ and $\Gamma, x:A, \Delta \vdash b \equiv c : B$ are derivable, then $\Gamma, \Delta[a/x] \vdash b[a/x] \equiv c[a/x] : B[a/x]$ is derivable;
- (Subst₃) if $\Gamma \vdash a \equiv b : A$ and $\Gamma, x:A, \Delta \vdash c : C$ are derivable, then $\Gamma, \Delta[a/x] \vdash c[a/x] \equiv c[b/x] : C[a/x]$ is derivable.

## Depends on

- [Raw syntax and capture-avoiding substitution for intensional type theory](intensional-type-theory-syntax-and-substitution.md)
- [Context, typing, and equality judgments for intensional type theory](intensional-type-theory-judgments-and-rules.md)

## Proof depends on

- [Admissibility of weakening in intensional type theory](admissibility-of-weakening-in-intensional-type-theory.md)

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://hott.github.io/book/hott-online-82-g578b85c.pdf), first edition (online version `first-edition-82-g578b85c`), Institute for Advanced Study, Princeton, 2013: Appendix A.2.1 (p. 434: distinctness of variables in contexts) and A.2.2 (p. 435 and fn. 2: Subst₁, Subst₂, and Subst₃ as admissible rules, stated without proof to be provable by induction on the structure of all derivations, with the local congruence principles implying Subst₂ and Subst₃).
