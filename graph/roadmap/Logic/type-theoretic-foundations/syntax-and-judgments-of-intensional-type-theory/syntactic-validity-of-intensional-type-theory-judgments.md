# Syntactic validity of typing and equality in intensional type theory

In the deductive system of [context, typing, and equality judgments for intensional type theory](intensional-type-theory-judgments-and-rules.md), derivable typing and judgmental equality judgments satisfy the two typing properties of Appendix A.2.3 (p. 436):

- if $\Gamma \vdash a : A$ is derivable, then $\Gamma \vdash A : \mathcal{U}_i$ is derivable for some $i \in \mathbb{N}$;
- if $\Gamma \vdash a \equiv b : A$ is derivable, then both $\Gamma \vdash a : A$ and $\Gamma \vdash b : A$ are derivable.

## Depends on

- [Context, typing, and equality judgments for intensional type theory](intensional-type-theory-judgments-and-rules.md)

## Proof depends on

- [Context well-formedness of derivable judgments in intensional type theory](context-well-formedness-of-derivable-judgments.md)
- [Admissibility of weakening in intensional type theory](admissibility-of-weakening-in-intensional-type-theory.md)
- [Admissibility of substitution in intensional type theory](admissibility-of-substitution-in-intensional-type-theory.md)

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://hott.github.io/book/hott-online-82-g578b85c.pdf), first edition (online version `first-edition-82-g578b85c`), Institute for Advanced Study, Princeton, 2013: Appendix A.2.3 (p. 436: metatheoretic properties that $\Gamma \vdash a : A$ implies $\Gamma \vdash A : \mathcal{U}_i$ for some $i$, and that $\Gamma \vdash a \equiv b : A$ implies $\Gamma \vdash a : A$ and $\Gamma \vdash b : A$).
