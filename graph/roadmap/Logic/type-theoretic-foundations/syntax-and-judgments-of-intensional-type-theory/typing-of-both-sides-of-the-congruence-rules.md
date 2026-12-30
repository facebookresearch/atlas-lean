# Both sides of the explicit congruence rules have the stated type

In the deductive system of the [judgments of intensional type theory](intensional-type-theory-judgments-and-rules.md), let all premises of one of the [explicit congruence rules](explicit-congruence-rules.md) be derivable, including its typing premises. Let the conclusion of the rule be $\Gamma \vdash s \equiv t : T$. Then $\Gamma \vdash s : T$ and $\Gamma \vdash t : T$ are derivable.

So the premises of the congruence rules contain all that is needed to type the right-hand side at the type of the left-hand side. The statement does not presuppose that the two sides of every derivable equation are typed.

## Depends on

- [Raw syntax and capture-avoiding substitution for intensional type theory](intensional-type-theory-syntax-and-substitution.md)
- [Context, typing, and equality judgments for intensional type theory](intensional-type-theory-judgments-and-rules.md)
- [Explicit congruence rules for intensional type theory](explicit-congruence-rules.md)

## Proof depends on

- [Context well-formedness of derivable judgments in intensional type theory](context-well-formedness-of-derivable-judgments.md)
- [Substitution of equal terms follows from congruence of application](substitution-of-equal-terms-from-application.md), its part on type families, for Π-ELIM-EQ and Σ-INTRO-EQ

## Related results

- [Syntactic validity of typing and equality in intensional type theory](syntactic-validity-of-intensional-type-theory-judgments.md) states the same for all derivable equations. This page is the step for the congruence rules in a proof by induction on derivations.

## Expansion

A good expansion treats the nine rules one after the other: the sides of a formation rule are typed by formation, and in the other rules the right-hand side is typed by introduction or elimination and then converted.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://hott.github.io/book/hott-online-82-g578b85c.pdf), first edition (online version `first-edition-82-g578b85c`), Institute for Advanced Study, Princeton, 2013: Appendix A.2.3, p. 436, for the metatheoretic property that both sides of a derivable equation are typed. The statement for the rules of the linked list is derived here.
