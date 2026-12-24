# Transport in a type family

For a type $A$, a family $P:A\to\mathcal U$, endpoints $x,y:A$ and a path $p:x=_A y$, transport is a function $\mathsf{transport}^{P}(p):P(x)\to P(y)$. It computes on reflexivity: $\mathsf{transport}^{P}(\mathsf{refl}_x,u)\equiv u$ for $u:P(x)$.

Fix $x$ and apply based path induction with motive $C(y,p):=P(x)\to P(y)$. At $(x,\mathsf{refl}_x)$ the identity function on $P(x)$ has the required type. This construction needs neither equality reflection nor univalence.

## Depends on

- [Context, typing, and equality judgments for intensional type theory](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-judgments-and-rules.md)
- [Dependent functions and application](dependent-functions-and-application.md)
- [Identity types and reflexivity](identity-types-and-reflexivity.md)
- [Based path induction](based-path-induction.md)

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of Mathematics*, first edition (2013), [book](https://homotopytypetheory.org/book/), §2.3, Lemma 2.3.1, and §1.12.2.
