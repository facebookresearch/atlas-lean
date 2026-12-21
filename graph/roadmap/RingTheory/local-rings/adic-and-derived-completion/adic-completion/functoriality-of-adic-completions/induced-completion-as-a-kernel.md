# The induced completion as the kernel of the completed quotient map

For a prime $p$, let

$$
A=\bigoplus_{n\ge 1}\mathbb Z/p\mathbb Z,\qquad
B=\bigoplus_{n\ge 1}\mathbb Z/p^n\mathbb Z.
$$

Let $i:A\to B$ take the generator $1$ in summand $n$ to $p^{n-1}$ in summand $n$, and let $q:B\to B/i(A)$ be the quotient map. Write hats for intrinsic $p$-adic completion and set $F_m=i^{-1}(p^mB)$ for $m\ge 0$.

The homomorphisms $A/F_m\to B/p^mB$ given by $a+F_m\mapsto i(a)+p^mB$ induce an isomorphism of abelian groups

$$
A_F=\varprojlim_{m\ge 0} A/F_m
\longrightarrow \ker\bigl(\widehat q:\widehat B\to\widehat{B/i(A)}\bigr).
$$

## Depends on

- [The completion of a sum of cyclic groups for the induced filtration](induced-completion-of-cyclic-summands.md)
- [Range of a linear map as a subspace of its target](../../../../../Algebra/modules/range-linear-map.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)
- [The adic completion of a module as compatible residues](completed-module-as-compatible-residues.md)
- [The map on completions induced by a linear map](completion-of-a-linear-map.md)
- [Semilinear equivalences — definition](../../../../../Algebra/modules/semilinear-equivalences/statement.md)

## Proof depends on

- [First isomorphism theorem for modules](../../../../../Algebra/modules/first-isomorphism-theorem-modules.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)
- [The adic completion of a module as compatible residues](completed-module-as-compatible-residues.md)
- [The map on completions induced by a linear map](completion-of-a-linear-map.md)

## Expansion

The missing proof prerequisite is left exactness of inverse limits of towers of abelian groups. Here the maps $q_m:B/p^mB\to (B/i(A))/p^m(B/i(A))$ induced by $q$ commute with reduction. The step from the levelwise kernel identifications to the completed kernel needs the compatible-family lemma that the natural map

$$
\varprojlim_{m\ge 0}\ker q_m\longrightarrow
\ker\left(\varprojlim_{m\ge 0}q_m\right)
$$

is an isomorphism. An expansion should link this lemma as a proof prerequisite and account for compatibility of the identifications $A/F_m\cong\ker q_m$ with reduction.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (22.7.1), p. 132, for left exactness of inverse limits, and Exercise (22.19)(1)–(3), pp. 134–135, and solution p. 235 (not read; unverified).
