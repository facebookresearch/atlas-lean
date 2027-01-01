# The $3\times3\times3$ hyperdeterminant in invariant coordinates

Let $V_i=\mathbb C^3$ for $i=1,2,3$, with fixed ordered bases. On $V=V_1\otimes V_2\otimes V_3$, let $G=\mathrm{SL}(V_1)\times\mathrm{SL}(V_2)\times\mathrm{SL}(V_3)$ act on the three factors separately. The hyperdeterminant $\Delta_{333}$ is a homogeneous equation of degree $36$ for the hypersurface in $\mathbb P(V)$ dual to the Segre variety in $\mathbb P(V^*)$. This equation is defined up to a nonzero scalar; use the representative in Theorem 3.1 of Bremner, Hu and Oeding.

The invariant coordinates $I_6,I_9,I_{12}$ are the Bremner–Hu generators specified on p. 2 of the cited manuscript, with their subscripts giving ordinary polynomial degrees. To specify the normalization, write $E_{ijk}$ for the tensor with its only nonzero entry a $1$ in position $(i,j,k)$, and put

$$
\begin{aligned}
X_1&=E_{111}+E_{222}+E_{333},\\
X_2&=E_{123}+E_{231}+E_{312},\\
X_3&=E_{132}+E_{213}+E_{321}.
\end{aligned}
$$

On $u=a_1X_1+a_2X_2+a_3X_3$, set $t_i=a_i^3$. The restrictions in (5) are

$$
\begin{aligned}
I_6(u)&=\sum_i t_i^2-10\sum_{i<j}t_it_j,\\
I_9(u)&=-(t_1-t_2)(t_1-t_3)(t_2-t_3),\\
I_{12}(u)&=\sum_{i\ne j}t_i^3t_j-4\sum_{i<j}t_i^2t_j^2
              +2t_1t_2t_3(t_1+t_2+t_3).
\end{aligned}
$$

Here the indices range from $1$ to $3$, and the first sum for $I_{12}$ is over ordered pairs. With these specific generators the identity on **all of $V$** is

$$
\Delta_{333}
=I_6^3I_9^2-I_6^2I_{12}^2+36I_6 I_9^2 I_{12}+108I_9^4-32I_{12}^3.
$$

The degree labels alone would not fix this formula: adding a multiple of $I_6^2$ changes the choice of degree-twelve generator.

## Depends on

- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [A product basis for the tensor product of free modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md)
- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Segre embedding](../../../../AlgebraicGeometry/schemes-and-morphisms/projective-schemes-and-adic-thickenings/segre-embedding/README.md), here the map taking three projective covectors to the line of their tensor product.
- The projective dual as the Zariski closure of the tangent hyperplanes, and the hyperdeterminant as a defining equation of the dual Segre hypersurface (Definitions 2.1–2.2 and the start of p. 4).
- [Tensor product maps](../../../../LinearAlgebra/multilinear-algebra/tensor-product-maps/README.md), for the action by $g_1\otimes g_2\otimes g_3$.
- [Invariant polynomial of a matrix group](../../finiteness-of-rings-of-invariants/is-invariant.md), applied to the image of the product of the three special linear groups on the tensor space.
- [Homogeneity for a choice of variable weights](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md), with weight one on each tensor entry.
- The Bremner–Hu generators in the orbit-sum conventions recalled on p. 2; the degree-twelve choice matters, not just its degree.

## Proof depends on

- [The seven-term form of the ternary tensor hyperdeterminant](seven-monomials-of-weight-thirty-six.md)
- [Vanishing of the hyperdeterminant along three zero corner edges](vanishing-along-three-corner-edges.md)
- [The rational null space of the ten invariant evaluations](rational-kernel-of-the-invariant-evaluations.md)
- [Invertible row operations preserve the null space](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/ker-mul-vec-lin-mul-left-is-unit.md), to use the same rational row operations over the complex numbers.
- The identification of Table 3 with evaluations of the seven monomials on arrays having the three zero edges, in the chosen generator normalization (§5, p. 8).

## Expansion

Specify the three generators in the orbit-sum convention recalled on p. 2 and check their restrictions (5). Supply exact zero-edge tensor witnesses for the evaluation rows of Table 3 and verify the entries, not just the null space. Transport the rational elimination to $\mathbb C$ and fix the scalar by the normalization following (4). The identity must hold on the entire tensor space, not just on the displayed three-parameter family.

## Sources

- Murray Bremner, Jiaxiong Hu and Luke Oeding, [*The $3\times3\times3$ hyperdeterminant as a polynomial in the fundamental invariants for $\mathrm{SL}_3(\mathbb C)\times\mathrm{SL}_3(\mathbb C)\times\mathrm{SL}_3(\mathbb C)$*](https://arxiv.org/pdf/1310.3257v2), arXiv:1310.3257v2 (17 February 2014), equation (HD) and the attribution to Vinberg, p. 1; the Bremner–Hu generator conventions, p. 2; Definitions 2.1–2.2, p. 3; Lemma 2.3 and Theorem 3.1, p. 4; the scale after (4) and the three basic tensors, p. 5; restrictions (5), p. 6; §5, Table 3 and its null-space assertion, p. 8.
- The [arXiv record](https://arxiv.org/abs/1310.3257) announces publication in *Mathematics in Computer Science* and gives the journal reference and DOI (listing read 19 December 2026). Journal edition: [*Math. Comput. Sci.* **8** (2014), no. 2, 147–156](https://doi.org/10.1007/s11786-014-0186-9) (not read; unverified).
