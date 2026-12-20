# Admissibility of weakening in intensional type theory

In the deductive system of [context, typing, and equality judgments for intensional type theory](intensional-type-theory-judgments-and-rules.md), over the [raw syntax and capture-avoiding substitution](intensional-type-theory-syntax-and-substitution.md), the two weakening rules of Appendix A.2.2 (p. 435) are admissible: for any contexts $\Gamma$ and $\Delta$, expressions $A, B, b, c$, universe level $i \in \mathbb{N}$, and variable $x$ distinct from the variables of $\Gamma$ and $\Delta$ (Appendix A.2.1, p. 434),

- (Wkg₁) if $\Gamma \vdash A : \mathcal{U}_i$ and $\Gamma, \Delta \vdash b : B$ are derivable, then $\Gamma, x:A, \Delta \vdash b : B$ is derivable;
- (Wkg₂) if $\Gamma \vdash A : \mathcal{U}_i$ and $\Gamma, \Delta \vdash b \equiv c : B$ are derivable, then $\Gamma, x:A, \Delta \vdash b \equiv c : B$ is derivable.

## Depends on

- [Raw syntax and capture-avoiding substitution for intensional type theory](intensional-type-theory-syntax-and-substitution.md)
- [Context, typing, and equality judgments for intensional type theory](intensional-type-theory-judgments-and-rules.md)

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://hott.github.io/book/hott-online-82-g578b85c.pdf), first edition (online version `first-edition-82-g578b85c`), Institute for Advanced Study, Princeton, 2013: Appendix A.2.1 (p. 434: distinctness of variables in contexts) and A.2.2 (p. 435 and fn. 2: Wkg₁ and Wkg₂ as admissible rules, stated without proof to be provable by induction on the structure of all derivations).
