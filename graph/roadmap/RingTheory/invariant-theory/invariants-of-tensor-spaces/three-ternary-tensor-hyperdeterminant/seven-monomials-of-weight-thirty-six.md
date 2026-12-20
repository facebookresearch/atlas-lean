# The seven-term form of the ternary tensor hyperdeterminant

Let $V_i=\mathbb C^3$ be three ordered factors with chosen bases and $V=V_1\otimes V_2\otimes V_3$. Let $\mathrm{SL}(V_1)\times\mathrm{SL}(V_2)\times\mathrm{SL}(V_3)$ act factorwise, and take the Bremner–Hu fundamental invariants $I_6,I_9,I_{12}$ of the indicated degrees. Write $\Delta_{333}$ for a nonzero scalar choice of the degree-$36$ hyperdeterminant, the homogeneous equation of the dual to the Segre variety of projective decomposable tensors in $\mathbb P(V^*)$.

For some $a,b,c,d,e,f,g\in\mathbb C$ the following polynomial identity holds on $V$:

$$
\Delta_{333}=a I_6^6+b I_6^4 I_{12}+c I_6^3 I_9^2+d I_6^2 I_{12}^2
+e I_6 I_9^2 I_{12}+f I_9^4+g I_{12}^3.
$$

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

- [Homogeneous weights add under multiplication](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weight-of-a-product.md)
- [Coefficients of a weighted component](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/coefficient-test.md), with generator weights $6,9,12$.
- Free generation of the invariant algebra in degrees $6,9,12$ and invariance and degree $36$ of the hyperdeterminant, recalled on p. 1.

## Expansion

Supply the invariant-algebra and hyperdeterminant inputs. Track the grading of the homomorphism from the polynomial ring in the three generators and enumerate the nonnegative solutions of $6i+9j+12k=36$. Do not fix a scale from the degrees alone.

## Sources

- Murray Bremner, Jiaxiong Hu and Luke Oeding, [*The $3\times3\times3$ hyperdeterminant as a polynomial in the fundamental invariants for $\mathrm{SL}_3(\mathbb C)\times\mathrm{SL}_3(\mathbb C)\times\mathrm{SL}_3(\mathbb C)$*](https://arxiv.org/pdf/1310.3257v2), arXiv:1310.3257v2 (17 February 2014), the descriptions attributed to Vinberg and to Gelfand and coauthors and equation (HD), p. 1; the choice of generators, p. 2; Definitions 2.1–2.2 and the dual equation, pp. 3–4.
- The [arXiv record](https://arxiv.org/abs/1310.3257) announces publication in *Mathematics in Computer Science* and gives the journal reference and DOI (listing read 19 December 2026). Journal edition: [*Math. Comput. Sci.* **8** (2014), no. 2, 147–156](https://doi.org/10.1007/s11786-014-0186-9) (not read; unverified).
