# The rational null space of the ten invariant evaluations

For $x,y,z\in\mathbb Q$ write

$$
R(x,y,z)=(x^6,x^4z,x^3y,x^2z^2,xyz,y^2,z^3).
$$

Form a $10\times7$ rational matrix $A$ by taking the rows $R(x,y,z)$ for the following triples in order, retaining repetitions:

$$
\begin{aligned}
&(48,256,-96),\ (20,16,-16),\ (12,4,-6),\ (65,64,-136),\ (48,256,-96),\\
&(9,1,-3),\ (-4,4,2),\ (49,36,-78),\ (12,4,-6),\ (-15,4,-6).
\end{aligned}
$$

The solutions $v\in\mathbb Q^7$ of $Av=0$ form the span over $\mathbb Q$ of the single column vector

$$
(0,0,-1/32,1/32,-9/8,-27/8,1)^{\mathsf T}.
$$

## Depends on

- [Matrices and matrix algebra](../../../../LinearAlgebra/matrix-algebra/README.md)
- [Linear map](../../../../Algebra/modules/linear-map.md), for the map $v\mapsto Av$.
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)

## Proof depends on

- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md), for exact elimination over the rational numbers.
- [Invertible row operations preserve the null space](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/ker-mul-vec-lin-mul-left-is-unit.md)

## Sources

- Murray Bremner, Jiaxiong Hu and Luke Oeding, [*The $3\times3\times3$ hyperdeterminant as a polynomial in the fundamental invariants for $\mathrm{SL}_3(\mathbb C)\times\mathrm{SL}_3(\mathbb C)\times\mathrm{SL}_3(\mathbb C)$*](https://arxiv.org/pdf/1310.3257v2), arXiv:1310.3257v2 (17 February 2014), column order in (HD), p. 1; vector (4), p. 5; §5, Table 3 and the null-space assertion immediately before it, p. 8. The triples encode its integer rows with $x=I_6$, $y=I_9^2$ and $z=I_{12}$ in the monomial formula. They are not tensor coordinates.
- The [arXiv record](https://arxiv.org/abs/1310.3257) announces publication in *Mathematics in Computer Science* and gives the journal reference and DOI (listing read 19 December 2026). Journal edition: [*Math. Comput. Sci.* **8** (2014), no. 2, 147–156](https://doi.org/10.1007/s11786-014-0186-9) (not read; unverified).
