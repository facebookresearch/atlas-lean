# Cyclic coefficient multiplication and transposition

Let $u=\sum_i u_i\phi^i$ in the Frobenius group algebra $k[G]$ of $\mathbb F_{q^n}/\mathbb F_q$. Index rows and columns by residues modulo $n$ and put $(C_u)_{ij}=u_{j-i}$. This correspondence is bijective onto the circulant matrices, those unchanged when both indices are shifted together. It satisfies

$$C_1=I_n,\qquad C_{uv}=C_u C_v,\qquad C_{\bar u}=C_u^{\mathsf T}.$$

In particular it identifies group-algebra units with invertible circulant matrices.

## Depends on

- [The Frobenius group algebra and its involution](frobenius-algebra-action.md)
- [Unit: an element with a two-sided inverse](../../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [The Frobenius group algebra and its involution](frobenius-algebra-action.md)
- [Cyclic group](../../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)

## Expansion

The first row recovers all the coefficients. Compute a matrix product by summing over its intermediate residue; these sums are the cyclic convolution coefficients of the algebra product. Swapping the indices negates the difference. The inverse of an invertible circulant is again circulant.

## Sources

- F. Arnault, E. J. Pickett and S. Vinatier, [*Construction of self-dual normal bases and their complexity*](https://arxiv.org/pdf/1007.4899v2), arXiv:1007.4899v2 (6 May 2011), §1.1, equation (1) and the surrounding identities, p. 5; inverse circulants on p. 6. Published in *Finite Fields and Their Applications* 18 (2012), 458–472.
