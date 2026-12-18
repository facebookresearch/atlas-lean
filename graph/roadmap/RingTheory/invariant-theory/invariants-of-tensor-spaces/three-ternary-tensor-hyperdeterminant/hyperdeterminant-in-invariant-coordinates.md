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

- [Tensor product maps](../../../../LinearAlgebra/multilinear-algebra/tensor-products/tensor-product-maps/README.md) gives the factorwise action: a triple $(g_1,g_2,g_3)$ acts by $g_1\otimes g_2\otimes g_3$.
- The [Segre embedding](../../../../AlgebraicGeometry/schemes-and-morphisms/projective-schemes-and-adic-thickenings/segre-embedding/README.md) sends three projective covectors to their projective tensor product; its dual is the closure of its tangent hyperplanes (Definitions 2.1–2.2, v2, p. 3).

## Proof depends on

- Equation (HD) (v2, p. 1) lists the seven monomials of weighted degree $36$ in these coordinates, using Vinberg’s description of the invariant algebra as recalled there.
- Lemma 2.3 (v2, p. 4) supplies arrays on the dual hypersurface by setting each entry with at least two indices equal to $1$ to zero, so evaluation gives homogeneous linear equations on the seven coefficients.
- The rational nullspace calculation in §5, Table 3 (v2, p. 8), leaves one coefficient line, which with the scale chosen after (4) gives the displayed polynomial.

## Expansion

Formalize the polynomial identity for the ordered tensor factors with the invariant coordinates normalized as above.

## Sources

- Murray Bremner, Jiaxiong Hu and Luke Oeding, [*The $3\times3\times3$ hyperdeterminant as a polynomial in the fundamental invariants for $\mathrm{SL}_3(\mathbb C)\times\mathrm{SL}_3(\mathbb C)\times\mathrm{SL}_3(\mathbb C)$*](https://doi.org/10.1007/s11786-014-0186-9), *Math. Comput. Sci.* **8** (2014), no. 2, 147–156. Locators refer to [arXiv:1310.3257v2](https://arxiv.org/pdf/1310.3257v2): (HD) and the attribution to Vinberg, p. 1; generator conventions from Bremner–Hu as recalled on p. 2; Lemma 2.3 and Theorem 3.1, p. 4; normalization after (4) and the tensors $X_i$, p. 5; restriction (5), p. 6; exact verification in §5, p. 8.
