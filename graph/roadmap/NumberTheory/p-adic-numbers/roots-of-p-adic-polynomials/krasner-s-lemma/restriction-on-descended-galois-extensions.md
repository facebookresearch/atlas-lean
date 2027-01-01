# Galois restriction after separable descent

Let $F$ be a field of arbitrary characteristic, complete for a nontrivial nonarchimedean absolute value. Let $U\subseteq F$ be dense and Henselian, meaning that the restricted absolute value extends uniquely to every algebraic extension of $U$. Fix an algebraic closure $\Omega$ of $F$ and let $U_s\subseteq\Omega$ be the subfield of elements separable algebraic over $U$.

Take finite separable extensions $F\subseteq K\subseteq L\subseteq\Omega$ with $L/K$ Galois and write $K_0=K\cap U_s$, $L_0=L\cap U_s$. Then $L_0/K_0$ is finite Galois and restriction is a group isomorphism

$$
\operatorname{Gal}(L/K)\longrightarrow\operatorname{Gal}(L_0/K_0),\qquad
\sigma\longmapsto\sigma|_{L_0}.
$$

## Depends on

- [Closest conjugate](is-closest-conjugate.md), for the unique extension of the absolute value of $F$ to its algebraic closure
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)

## Proof depends on

- [Finite separable descent in a fixed algebraic closure](separable-descent-in-a-fixed-closure.md)
- [Artin’s degree formula for a fixed field](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/artin-fixed-field-degree.md)

## Expansion

Check the tower hypotheses of the comparison citation. Keep separability over $F$ distinct from normality over $K$.

## Sources

For comparison only: J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979, Lemma 7, p. 89. The result in arbitrary characteristic is derived here.
