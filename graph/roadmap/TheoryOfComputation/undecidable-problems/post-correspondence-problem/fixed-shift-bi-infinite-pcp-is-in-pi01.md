# For a fixed shift, the bi-infinite Post correspondence problem is in Π⁰₁

Let $A$ and $B$ be finite alphabets, let $h,g:A^*\to B^*$ be morphisms, and fix an integer $S$. A *bi-infinite word* over $A$ is a sequence $w=(w(i))_{i\in\mathbb Z}$. The morphisms act on it by concatenating the blocks $h(w(i))$ and $g(w(i))$ in order. The *fixed-shift bi-infinite Post correspondence problem* $\mathbb Z\mathrm{PCP}_S$ asks whether there is such a $w$ for which

$$
h(w)(i)=g(w)(i+S)\qquad\text{for every }i\in\mathbb Z.
$$

**Theorem (Finkel, Halava, Harju and Sahla).** For every fixed $S\in\mathbb Z$, the set of codes of morphism pairs $(h,g)$ that have a solution to $\mathbb Z\mathrm{PCP}_S$ belongs to $\Pi^0_1$.

For each $n$, the source considers the finite test asking whether some word $i_{-n}\cdots i_{-1}i_0i_1\cdots i_n$ satisfies the shift-$S$ equality at every position where both finite images are defined. This test is decidable by finite search. A fixed-shift instance has a bi-infinite solution exactly when these tests succeed for every $n$, giving a universal quantifier over a decidable predicate.

The source places no nonerasing condition on $h$ and $g$. As in its definition of the bi-infinite problem, it does not separately discuss the case where concatenating the images of a candidate fails to produce a bi-infinite word.

## Depends on

- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, Vesa Halava, Tero Harju and Esa Sahla, "On bi-infinite and conjugate post correspondence problems", *RAIRO - Theoretical Informatics and Applications* 57 (2023), article 7, doi:[10.1051/ita/2023008](https://doi.org/10.1051/ita/2023008): Problem 5.1 and the proof of Theorem 5.2, pp. 9–10, including the finite-window formulation after the theorem. Read in the published open-access version.
