# Finite neighbor sets of coordinate ideals give finitely many ideals

Let $R_1$ and $R_2$ be nonzero commutative rings with identity, and put $R=R_1\times R_2$. The coordinate ideals $E_1=R_1\times\{0\}$ and $E_2=\{0\}\times R_2$ are vertices of the annihilating-ideal graph $\mathbb{AG}(R)$. If each has finitely many neighbors, then each factor has finitely many ideals, and so does $R$.

## Depends on

- [The graph of ideals with nonzero annihilator](ideal-vertices.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- Coordinatewise ring operations in $R_1\times R_2$.

## Proof

The ideals $E_1$ and $E_2$ are nonzero and have zero product, so they are vertices. For every nonzero ideal $I_1$ of $R_1$, the ideal $I_1\times\{0\}$ is nonzero, is distinct from $E_2$, and has zero product with $E_2$. The map $I_1\mapsto I_1\times\{0\}$ is therefore an injection from the nonzero ideals of $R_1$ into the neighbor set of $E_2$. Likewise, $I_2\mapsto\{0\}\times I_2$ injects the nonzero ideals of $R_2$ into the neighbor set of $E_1$. Including the zero ideal gives finitely many ideals in each factor.

For an ideal $K$ of $R$, let $K_1$ and $K_2$ be its coordinate projections; each is an ideal of its factor. Multiplying elements of $K$ by $(1,0)$ and $(0,1)$ shows that $K$ contains the two coordinate ideals $K_1\times\{0\}$ and $\{0\}\times K_2$. Taking sums gives $K_1\times K_2\subseteq K$, and the reverse inclusion holds by definition of the projections. Thus $K$ is determined by the pair $(K_1,K_2)$, of which there are only finitely many.

## Remarks

The cited text is the arXiv preprint.

## Sources

- M. Behboodi and Z. Rakeei, [*The Annihilating-Ideal Graph of Commutative Rings I*](https://arxiv.org/pdf/0808.3187v2), arXiv:0808.3187v2 (2011), §1, Theorem 1.4, proof of $(3)\Rightarrow(1)$, Case 2, p. 5; Proposition 1.6, proof, p. 6 for the description of ideals in a product.
