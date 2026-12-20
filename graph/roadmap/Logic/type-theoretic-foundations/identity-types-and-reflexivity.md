# Identity types and reflexivity

Work in the [intensional presentation](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-judgments-and-rules.md). The rules below are those of the HoTT book's Appendix A.2.10, which presents the (unbased) path induction principle of §1.12.1; $\Gamma$ is an arbitrary context.

- **Formation (=-FORM).** If $\Gamma\vdash A:\mathcal U_i$, $\Gamma\vdash a:A$ and $\Gamma\vdash b:A$, then $\Gamma\vdash a=_A b:\mathcal U_i$.
- **Introduction (=-INTRO).** If $\Gamma\vdash A:\mathcal U_i$ and $\Gamma\vdash a:A$, then $\Gamma\vdash\mathsf{refl}_a:a=_A a$.
- **Elimination (=-ELIM, path induction).** If $\Gamma,x:A,y:A,p:x=_A y\vdash C:\mathcal U_i$, $\Gamma,z:A\vdash c:C[z,z,\mathsf{refl}_z/x,y,p]$, $\Gamma\vdash a:A$, $\Gamma\vdash b:A$ and $\Gamma\vdash p':a=_A b$, then $\Gamma\vdash\mathsf{ind}_{=_A}(x.y.p.C,\,z.c,\,a,\,b,\,p'):C[a,b,p'/x,y,p]$.
- **Computation (=-COMP).** If $\Gamma,x:A,y:A,p:x=_A y\vdash C:\mathcal U_i$, $\Gamma,z:A\vdash c:C[z,z,\mathsf{refl}_z/x,y,p]$ and $\Gamma\vdash a:A$, then $\Gamma\vdash\mathsf{ind}_{=_A}(x.y.p.C,\,z.c,\,a,\,a,\,\mathsf{refl}_a)\equiv c[a/z]:C[a,a,\mathsf{refl}_a/x,y,p]$.

In $\mathsf{ind}_{=_A}$, the variables $x$, $y$ and $p$ are bound in the motive $C$, and $z$ is bound in the branch $c$. Substitution is capture-avoiding, as in the [raw syntax and substitution](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-syntax-and-substitution.md). Here $C[a,b,p'/x,y,p]$ substitutes $a$, $b$ and $p'$ for $x$, $y$ and $p$ simultaneously, and $c[a/z]$ substitutes $a$ for $z$. The eliminator lets **both** endpoints vary. There is no uniqueness rule for identity types.

An element $q$ with $\Gamma\vdash q:a=_A b$ witnesses *propositional* equality, an object-language type. It is not a rule for concluding the *judgmental* equality $\Gamma\vdash a\equiv b:A$, and no rule infers that judgment from such an element. These are rules about an object-language identity type, not an assertion that its elements are unique.

## Depends on

- [Raw syntax and capture-avoiding substitution for intensional type theory](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-syntax-and-substitution.md)
- [Context, typing, and equality judgments for intensional type theory](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-judgments-and-rules.md)

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://homotopytypetheory.org/book/), first edition (2013), §1.12.1 and Appendix A.2.10: rules =-FORM, =-INTRO, =-ELIM and =-COMP and the remark after them on the bound variables; Remark 1.12.2 on propositional versus judgmental equality.
