# A degree-dependent bound on generators of an Azumaya algebra

**Theorem (First–Reichstein–Williams, 1.5(a)).** Fix an infinite field $k$. Suppose that $R$ is a commutative $k$-algebra with identity, finitely generated over $k$, and write $d$ for its Krull dimension. Let $B$ be an Azumaya algebra over $R$ of degree $s\ge2$. Then

$$
\operatorname{gen}_R(B)\le \left\lfloor\frac{d}{s-1}\right\rfloor+2.
$$

Here $\operatorname{gen}_R(B)$ is the least size of a set generating $B$ as a **unital $R$-algebra**. Thus every element of $B$ is an $R$-linear combination of words in the chosen generators, including the empty word $1_B$. This is not a bound on the size of an $R$-module spanning set.

## Depends on

- [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md) gives two distinct uses of generation: $R$ is of finite type over $k$, whereas a generating set for $B$ must generate all of $B$ together with the image of $R$ under the structure map.
- [Krull dimension of a commutative semiring](../../../local-rings/krull-dimension/krull-dimension.md) measures $d$ by the lengths of strict chains of prime ideals in the base ring $R$.
- In the degree convention on p. 1, $B$ is an $R$-form of $M_s(k)$: there is a commutative $R$-algebra $S$ that is a [Faithfully flat module](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithfully-flat-module.md) over $R$, with an isomorphism $B\otimes_R S\cong M_s(S)$ of unital $S$-algebras. Degree means matrix size $s$, not module rank $s^2$.

## Proof depends on

- Over an algebraic closure of $k$, [Burnside's theorem on matrix algebras](../../../../Algebra/associative-algebras/burnside-matrix.md) identifies the locus $Z_r$ of nongenerating $r$-tuples of $s$-by-$s$ matrices with the union of the loci preserving a common proper nonzero subspace; Proposition 7.1 counts codimension $(r-1)i(s-i)$ for a common subspace of dimension $i$, giving codimension $(r-1)(s-1)$ for $Z_r$ (§7.1, pp. 13–14).
- With $r=\lfloor d/(s-1)\rfloor+2$, this codimension is strictly greater than $d$, so Theorem 6.1 gives $r$ algebra generators for every $R$-form of $M_s(k)$ (pp. 12, 14).

## Expansion

Express generation as equality of the generated unital subalgebra with $B$ and specialize the codimension criterion for forms to the matrix algebra of degree $s$.

## Related results

- [A generator bound from the maximal fibers of a finite algebra](https://github.com/facebookresearch/atlas-lean/blob/eb311df864eecc9e131815696f0ee4d09c6667e4/graph/roadmap/RingTheory/noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/generators-of-finite-algebras-from-their-fibers/maximal-fiber-generator-bound.md) (#48378) gives the earlier First–Reichstein bound from nonunital generation in the maximal fibers; it does not use the codimension of nongenerating matrix tuples.

## Sources

- Uriya A. First, Zinovy Reichstein and Ben Williams, *On the number of generators of an algebra over a commutative ring*, *Transactions of the American Mathematical Society* **375** (2022), no. 10, 7277–7321. DOI: `10.1090/tran/8720`. Locators for [arXiv:2012.07900v2](https://arxiv.org/abs/2012.07900v2): form and degree p. 1; Theorem 1.5(a) p. 3; Remark 1.6 p. 4; Theorem 6.1 p. 12; Proposition 7.1 and proof of the bound in §7.1, pp. 13–14.
