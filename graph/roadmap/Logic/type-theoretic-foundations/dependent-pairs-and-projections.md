# Dependent pairs and projections

Work in the [intensional presentation](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-judgments-and-rules.md). The rules below are those of the HoTT book's Appendix A.2.5; $\Gamma$ is an arbitrary context, and $\sum_{(x:A)}B$ binds free occurrences of $x$ in $B$.

- **Formation (Σ-FORM).** If $\Gamma\vdash A:\mathcal U_i$ and $\Gamma,x:A\vdash B:\mathcal U_i$, then $\Gamma\vdash\sum_{(x:A)}B:\mathcal U_i$.
- **Introduction (Σ-INTRO).** If $\Gamma,x:A\vdash B:\mathcal U_i$, $\Gamma\vdash a:A$ and $\Gamma\vdash b:B[a/x]$, then $\Gamma\vdash(a,b):\sum_{(x:A)}B$.
- **Elimination (Σ-ELIM).** If $\Gamma,z:\sum_{(x:A)}B\vdash C:\mathcal U_i$, $\Gamma,x:A,y:B\vdash g:C[(x,y)/z]$ and $\Gamma\vdash p:\sum_{(x:A)}B$, then $\Gamma\vdash\mathsf{ind}_{\sum_{(x:A)}B}(z.C,\,x.y.g,\,p):C[p/z]$.
- **Computation (Σ-COMP).** If $\Gamma,z:\sum_{(x:A)}B\vdash C:\mathcal U_i$, $\Gamma,x:A,y:B\vdash g:C[(x,y)/z]$, $\Gamma\vdash a:A$ and $\Gamma\vdash b:B[a/x]$, then $\Gamma\vdash\mathsf{ind}_{\sum_{(x:A)}B}(z.C,\,x.y.g,\,(a,b))\equiv g[a,b/x,y]:C[(a,b)/z]$.

The eliminator $\mathsf{ind}_{\sum_{(x:A)}B}$ is a primitive two of whose arguments contain binders: $z$ is bound in the motive $C$, and $x$ and $y$ are bound in the branch $g$. Substitution is capture-avoiding, as in the [raw syntax and substitution](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-syntax-and-substitution.md). Here $C[p/z]$ is the result of substituting $p$ for $z$ in $C$, and $g[a,b/x,y]$ substitutes $a$ for $x$ and $b$ for $y$ simultaneously. There is no uniqueness rule: the presentation postulates no judgmental η-rule for pairs. When $x$ does not occur free in $B$, the cartesian product is *defined* as $A\times B:\equiv\sum_{(x:A)}B$.

**Projections.** For $\Gamma\vdash p:\sum_{(x:A)}B$, define

- $\mathsf{pr}_1(p):\equiv\mathsf{ind}_{\sum_{(x:A)}B}(z.A,\,x.y.x,\,p)$, so that $\Gamma\vdash\mathsf{pr}_1(p):A$;
- $\mathsf{pr}_2(p):\equiv\mathsf{ind}_{\sum_{(x:A)}B}(z.B[\mathsf{pr}_1(z)/x],\,x.y.y,\,p)$, so that $\Gamma\vdash\mathsf{pr}_2(p):B[\mathsf{pr}_1(p)/x]$.

The second definition is well typed because Σ-COMP gives $\Gamma,x:A,y:B\vdash\mathsf{pr}_1((x,y))\equiv x:A$, so that the branch $y$, of type $B$, has the type $B[\mathsf{pr}_1((x,y))/x]$ that the motive requires, up to judgmental equality. On a pair, Σ-COMP gives $\Gamma\vdash\mathsf{pr}_1((a,b))\equiv a:A$ and $\Gamma\vdash\mathsf{pr}_2((a,b))\equiv b:B[a/x]$. The projections are derived operations, not the primitive eliminator; they are the projections of §1.6, written here as operations on terms in the style of Appendix A.2.

## Depends on

- [Raw syntax and capture-avoiding substitution for intensional type theory](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-syntax-and-substitution.md)
- [Context, typing, and equality judgments for intensional type theory](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-judgments-and-rules.md)

## Proof depends on

- [Admissibility of weakening in intensional type theory](syntax-and-judgments-of-intensional-type-theory/admissibility-of-weakening-in-intensional-type-theory.md)
- [Admissibility of substitution in intensional type theory](syntax-and-judgments-of-intensional-type-theory/admissibility-of-substitution-in-intensional-type-theory.md)

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://homotopytypetheory.org/book/), first edition (2013), §1.6 (the projections, the second defined by induction with motive $B(\mathsf{pr}_1(p))$) and Appendix A.2.5 (rules Σ-FORM, Σ-INTRO, Σ-ELIM and Σ-COMP, the binding of $z$, $x$ and $y$, the definition of $A\times B$, and the remark that no judgmental uniqueness principle is postulated).
