# Dependent functions and application

Work in the [intensional presentation](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-judgments-and-rules.md). The rules below are those of the HoTT book's Appendix A.2.4; $\Gamma$ is an arbitrary context.

- **Formation (Π-FORM).** If $\Gamma\vdash A:\mathcal U_i$ and $\Gamma,x:A\vdash B:\mathcal U_i$, then $\Gamma\vdash\prod_{(x:A)}B:\mathcal U_i$.
- **Introduction (Π-INTRO).** If $\Gamma,x:A\vdash b:B$, then $\Gamma\vdash\lambda(x:A).b:\prod_{(x:A)}B$.
- **Elimination (Π-ELIM).** If $\Gamma\vdash f:\prod_{(x:A)}B$ and $\Gamma\vdash a:A$, then $\Gamma\vdash f(a):B[a/x]$.
- **Computation (Π-COMP, β).** If $\Gamma,x:A\vdash b:B$ and $\Gamma\vdash a:A$, then $\Gamma\vdash(\lambda(x:A).b)(a)\equiv b[a/x]:B[a/x]$.
- **Uniqueness (Π-UNIQ, η).** If $\Gamma\vdash f:\prod_{(x:A)}B$, then $\Gamma\vdash f\equiv\lambda(x:A).f(x):\prod_{(x:A)}B$, the bound variable $x$ being chosen not free in $f$.

Substitution is capture-avoiding, as in the [raw syntax and substitution](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-syntax-and-substitution.md). Here $b[a/x]$ is the result of substituting $a$ for $x$ in $b$. The expression $\lambda(x:A).b$ binds free occurrences of $x$ in $b$, as $\prod_{(x:A)}B$ does in $B$. The book abbreviates $\lambda(x:A).b$ as $\lambda x.b$, the omitted type $A$ to be filled in before type-checking, and writes Π-UNIQ in that form. When $x$ does not occur free in $B$, the non-dependent function type is *defined* as $A\to B:\equiv\prod_{(x:A)}B$.

Computation and uniqueness are **judgmental** equalities. The uniqueness rule does not assert that pointwise propositional equality is equality of functions.

## Depends on

- [Raw syntax and capture-avoiding substitution for intensional type theory](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-syntax-and-substitution.md)
- [Context, typing, and equality judgments for intensional type theory](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-judgments-and-rules.md)

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://homotopytypetheory.org/book/), first edition (2013), §1.4 and Appendix A.2.4: rules Π-FORM, Π-INTRO, Π-ELIM, Π-COMP and Π-UNIQ, and the remarks after them on binding, the definition of $A\to B$ and the abbreviation $\lambda x.b$.
