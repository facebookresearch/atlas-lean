# The natural transformation of an image-finite set of GSOS rules

Let $A$ be a finite set of actions, $\Sigma$ a signature with finite arities, $T$ its
[term monad](term-monad-of-a-signature.md), and $BX = (\mathcal{P}_{\mathrm{fin}} X)^A$, the functor whose
coalgebras are the image-finite labelled transition systems; for $f \colon X \to Y$ and $\beta \in BX$,
$(Bf)(\beta)(a)$ is the image $f[\beta(a)]$. Let $R$ be an image-finite set of
[GSOS rules](gsos-rule.md).

For a set $X$, let

$$
[\![R]\!]_X \colon \coprod_{\sigma \in \Sigma} (X \times BX)^{\mathrm{ar}(\sigma)} \to BTX
$$

send $\sigma((u_1, \beta_1), \dots, (u_n, \beta_n))$ to the function whose value at $c \in A$ is the set of the terms
$(Th)(t)$, for all rules of $R$ with conclusion $\sigma(x_1, \dots, x_n) \xrightarrow{c} t$ and positive and negative
premises as in the definition, and for all functions $h$ from the variables of the rule to $X$, such that

- $h(x_i) = u_i$ for all $i$, and $h(y^a_{ij}) \in \beta_i(a)$ for all $i$, $a \in A_i$ and $j$;
- $\beta_i(b) = \emptyset$ for all $i$ and $b \in B_i$.

Then these sets are finite, so $[\![R]\!]_X$ is well defined, and the functions $[\![R]\!]_X$ form a natural
transformation $[\![R]\!] \colon \Sigma(\mathrm{Id} \times B) \Rightarrow BT$.

## Expansion

A good expansion links a page for image-finite labelled transition systems as coalgebras of $B$.

## Depends on

- [GSOS rule](gsos-rule.md)
- [Term monad of a signature](term-monad-of-a-signature.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)
- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md), for the coalgebras of $B$

## Proof depends on

None.

## Sources

- The result is derived here from the linked definitions. The definition of $[\![R]\!]$ is that of D. Turi and
  G. Plotkin, "Towards a mathematical operational semantics", LICS 1997, 280–291,
  [doi:10.1109/LICS.1997.614955](https://doi.org/10.1109/LICS.1997.614955), Section 1, display (4) with
  Condition 1.1 (not read; unverified).
