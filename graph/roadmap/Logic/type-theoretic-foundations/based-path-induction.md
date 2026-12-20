# Based path induction

Fix $A:\mathcal U_i$ and $a:A$. For a family of types $C(y,p)$ indexed by $y:A$ and $p:a=_A y$, and $c:C(a,\mathsf{refl}_a)$, based path induction gives $J_a(C,c,y,p):C(y,p)$. It computes judgmentally at reflexivity: $J_a(C,c,a,\mathsf{refl}_a)\equiv c$. The endpoint $y$ varies together with the path; it cannot be fixed first to infer that every loop is reflexivity.

In the chosen presentation the *unbased* eliminator is primitive. To construct the based one, use it with the motive that, for $x,y:A$ and $p:x=_A y$, takes every family $E(z,q)$ of small types on paths $q:x=_A z$ and returns a function $E(x,\mathsf{refl}_x)\to E(y,p)$. On reflexivity this function is the identity for each $E$. Instantiate at $x=a$, then apply the result to $C$ and $c$. The unbased computation rule and function β give the displayed judgmental equality. Quantifying over all such $\mathcal U_j$-valued families uses a higher universe; cumulativity allows the inputs to be read at a common level.

## Depends on

- [Context, typing, and equality judgments for intensional type theory](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-judgments-and-rules.md)
- [Identity types and reflexivity](identity-types-and-reflexivity.md)
- [Dependent functions and application](dependent-functions-and-application.md)

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://homotopytypetheory.org/book/), first edition (2013), §§1.12.1–1.12.2, especially the derivation of based from unbased induction and the universe-level observation after it.
