# Bunched lambda-calculus and typing

The *bunched $\lambda$-calculus* (also called the $\alpha\lambda$-calculus) is the proof-term assignment for natural deduction in the logic of bunched implications, equipping simply typed $\lambda$-terms with both additive ($\to$, $\times$, $1$) and multiplicative ($-\mkern-6mu\ast$, $\ast$, $I$) type constructors over tree-structured typing contexts.

Typing contexts $\Gamma$ are *bunches* generated from variable bindings $x : A$, the additive empty bunch $\emptyset_a$, and the multiplicative empty bunch $\emptyset_m$ by two binary constructors: additive combination $\Gamma ; \Delta$ (admitting weakening and contraction) and multiplicative combination $\Gamma , \Delta$ (requiring disjoint variable sets, without weakening or contraction). Term syntax pairs two abstraction and application forms:

- additive abstraction $\lambda x{:}A.\, t : A \to B$ from $\Gamma ; x{:}A \vdash t : B$, and additive application $t\, u : B$ from $\Gamma \vdash t : A \to B$ and $\Gamma \vdash u : A$ (sharing context $\Gamma$);
- multiplicative abstraction $\alpha x{:}A.\, t : A -\mkern-6mu\ast B$ from $\Gamma , x{:}A \vdash t : B$, and multiplicative application $t @ u : B$ from $\Gamma \vdash t : A -\mkern-6mu\ast B$ and $\Delta \vdash u : A$ under the combined bunch $\Gamma , \Delta$ (splitting resources).

Pairs $\langle t, u \rangle : A \times B$ share their context additively, whereas multiplicative pairs $(t, u) : A \ast B$ split their contexts multiplicatively, with corresponding projections and `let`-elimination rules.

## Depends on

- [Formulas and bunches of BI](../formulas-and-bunches-of-bi.md)
- [Natural deduction for BI](../natural-deduction-for-bi.md)

## Proof depends on

None.

## Sources

- D. J. Pym, *The Semantics and Proof Theory of the Logic of Bunched Implications*, Applied Logic Series Vol. 26, Kluwer Academic Publishers, 2002, [DOI 10.1007/978-94-017-0091-7](https://doi.org/10.1007/978-94-017-0091-7), Chapter 3.
