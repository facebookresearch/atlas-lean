# Existentially definable totally real subsets of rings of integers of totally imaginary quadratic extensions

For a field $F$ of algebraic numbers, let $F^{(2)}$ be the compositum, in a fixed algebraic closure, of all extensions of $F$ of degree at most $2$. A field of algebraic numbers is *totally real* when all its elements are [totally real](jr-number-of-a-set-of-totally-real-numbers.md), and *totally imaginary* when none of its embeddings into $\mathbb C$ is real.

Let $K_0$ be totally real, write $K_1$ for the largest totally real subfield of $K_0^{(2)}$, let $K\supseteq K_1$ be totally real, and let $L$ be a quadratic extension of $K$ that is totally imaginary. Then there is a subset $X$ of the [ring of integers](../number-fields-embeddings/ring-of-integers.md) $\mathcal O_L$, defined in $\mathcal O_L$ by an existential formula of the language of rings, such that

$$
\mathcal O_{K_0}\subseteq X\subseteq\mathcal O_K.
$$

## Remarks

The source's claims beyond the statement above. Springer notes that the formula defining $X$ does not depend on the choice of $K_0$, $K_1$, $K$ or $L$ (Remark 3.4).

## Expansion

A good expansion states, as their own pages, the steps of Springer's proof: that $R_{2,L}$, the set of elements of $\mathcal O_L$ congruent to a rational integer modulo $2\mathcal O_L$, forms a subring of $\mathcal O_L$ that is existentially definable (Lemma 2.2); that the square of every unit of $R_{2,L}$ is a unit of $R_{2,K}$ (Corollary 2.7(a), which rests on Theorems 2.3 and 2.5 and Proposition 2.4); and the identities of Lemmas 3.1 and 3.2, which write $2(2d+1)$ as $u+1/u$ and $32d$ as $u^2+1/u^2-v^2-1/v^2$ with units $u,v$ of $R_{2,K_1}$ under the conditions stated there.

## Depends on

- [The JR-number of a set of totally real algebraic numbers](jr-number-of-a-set-of-totally-real-numbers.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../number-fields-embeddings/ring-of-integers.md)
- [Every field has an algebraic closure](../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)

## Proof depends on

None.

## Sources

- Caleb Springer, *Definability and decidability for rings of integers in totally imaginary fields*, Bull. Lond. Math. Soc. 56 (2024), no. 1, 306–318, doi:[10.1112/blms.12933](https://doi.org/10.1112/blms.12933) (not read; unverified); read in [arXiv:2207.00140v3](https://arxiv.org/abs/2207.00140v3) (CC BY 4.0), whose numbering and pages are used: Theorem 3.3 and Remark 3.4, with Section 2 (Definition 2.1, Lemma 2.2, Corollary 2.7) and Lemmas 3.1 and 3.2 for its proof.
