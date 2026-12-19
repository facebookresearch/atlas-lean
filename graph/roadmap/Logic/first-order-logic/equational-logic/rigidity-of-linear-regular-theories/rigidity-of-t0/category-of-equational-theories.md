# The category of equational theories

The *category of equational theories* $\mathbf{ET}$ has [equational theories](../linear-regular-equational-theories.md) $T = (L, A)$ as its objects. A morphism from $T = (L, A)$ to $T' = (L', A')$ in $\mathbf{ET}$ is an equivalence class $[I]$ of [interpretations](../interpretations-of-equational-theories.md) $I : T \to T'$ under the equivalence relation $I \sim I'$ that holds when

$$
A' \vdash I(f) = I'(f) : \vec x_n
$$

in the [equational calculus](../../equational-calculus.md) for every $n \in \omega$ and every $f \in L_n$. Identities and composition in $\mathbf{ET}$ are defined as follows:

- For each equational theory $T = (L, A)$, the *identity morphism* $\mathrm{id}_T := [\mathrm{Id}_T] : T \to T$ is represented by the interpretation $\mathrm{Id}_T$ that sends every $n$-ary function symbol $f \in L_n$ ($n \in \omega$) to the term in context $f(x_1, \dots, x_n) : \vec x_n$ (for a nullary symbol $f \in L_0$, the constant term $f : \vec x_0$ in the empty context $\vec x_0$).
- Given morphisms $[I] : T \to T'$ and $[J] : T' \to T''$, their *composite* $[J] \circ [I] := [J \circ I] : T \to T''$ is represented by the interpretation $J \circ I : T \to T''$ defined by

$$
(J \circ I)(f) := \bar J(I(f)) : \vec x_n
$$

for every $n \in \omega$ and every $f \in L_n$, where $\bar J$ is the extension of $J$ to terms of [Interpretations of equational theories](../interpretations-of-equational-theories.md).

With these objects, morphisms, identities and composition, $\mathbf{ET}$ is a [category](../../../../../CategoryTheory/categories-and-functors/category.md). Two equational theories $T$ and $T'$ are *isomorphic* in $\mathbf{ET}$ when there exist morphisms $[I] : T \to T'$ and $[J] : T' \to T$ in $\mathbf{ET}$ that are mutually inverse, meaning $[J] \circ [I] = \mathrm{id}_T$ and $[I] \circ [J] = \mathrm{id}_{T'}$.

## Remarks

The source's claims beyond the statement above. Szawiel and Zawadowski introduce $\mathbf{ET}$ with interpretations identified modulo provable equality (2014, Section 2, pp. 4–5), use mutually inverse interpretations to show isomorphism in $\mathbf{ET}$ (2014, Section 6, p. 26), and evaluate composed interpretations by extending the second interpretation to terms and recognizing $a \mapsto a(x_1, \dots, x_n) : \vec x_n$ as the identity (2015, Section 6, proof of Proposition 6.1, p. 28).

## Depends on

- [Equational calculus](../../equational-calculus.md)
- [Linear-regular equational theories](../linear-regular-equational-theories.md)
- [Interpretations of equational theories](../interpretations-of-equational-theories.md)
- [Category](../../../../../CategoryTheory/categories-and-functors/category.md)

## Proof depends on

None.

## Sources

- S. Szawiel and M. Zawadowski, "Theories of analytic monads", *Mathematical Structures in Computer Science* 24(6), 2014, article e240604, doi:10.1017/S0960129513000868 (not read; unverified); read as [arXiv:1204.2703v2](https://arxiv.org/abs/1204.2703v2) (28 April 2012): Section 2, pp. 4–5 (the category $\mathbf{ET}$ of equational theories and identification of interpretations modulo provable equality), and Section 6, p. 26 (isomorphism in $\mathbf{ET}$ via mutually inverse interpretations).
- S. Szawiel and M. Zawadowski, "Monads of Regular Theories", *Applied Categorical Structures* 23(3), 2015, pp. 215–262, doi:10.1007/s10485-013-9331-x (not read; unverified); read as [arXiv:1207.0121v1](https://arxiv.org/abs/1207.0121v1) (30 June 2012): Section 6, proof of Proposition 6.1, p. 28 (composition of interpretations by term extension and identity sending $a \in L_n$ to $a(x_1, \dots, x_n) : \vec x_n$).
- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X (not read; unverified); read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1) (22 April 2012): Section 2, p. 2 (interpretations, their extension to terms, and identification modulo provable equality).
