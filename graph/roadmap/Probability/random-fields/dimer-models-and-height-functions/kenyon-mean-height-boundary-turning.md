# Limiting mean domino height from boundary turning

Let $U\subset\mathbb C$ be a bounded smooth Jordan domain and $d_0\in\partial U$. Use simply connected Temperleyan approximants $P_\varepsilon$ of mesh $\varepsilon\downarrow0$: the corner squares of the original polyomino have type $B_1$ (square-centre parity $(0,1)$), the removed outer boundary square of that type is within $O(\varepsilon)$ of $d_0$, and the approximation follows the directed tangent and local straight-boundary conventions of §5.3. The tilings are uniform, and $h_\varepsilon$ denotes the integer Thurston height on square corners. In the flat-reference setup of §6.2, fix the height to zero at the reference corner $b^\varepsilon$ within $O(\varepsilon)$ of $b\in\partial U\setminus\{d_0\}$. Fix a reference radius $\delta>0$ independent of the mesh. For all sufficiently small $\varepsilon$, the lattice boundary is horizontal in the $\delta$-neighborhood of $b$, with the interior above it. Both $b^\varepsilon$ and the observation corner $z^\varepsilon$ are lower-left corners of squares of type $B_1$.

For the marked Jordan domain $(U,d_0)$, let $F_0,F_1$ be Kenyon’s normalized kernels of §5.3. Write

$$
R(v)=\left.\left(F_0(v,w)+F_1(v,w)-\frac{2}{\pi(w-v)}\right)\right|_{w=v},
$$

where the evaluation is after removing the pole. For $z\in U$ and observation corners $z^\varepsilon$ within $O(\varepsilon)$ of $z$, the limiting mean in the above normalization is the profile of §6.2, p. 789:

$$
\lim_{\varepsilon\downarrow0}\mathbb E h_\varepsilon(z^\varepsilon)
=\frac12+2\operatorname{Im}\int_b^z R(v)\,dv.
$$

The integral is along an interior curve from the reference boundary point, taken by the limit at that endpoint. With an additive change to the lattice height normalization the same constant is added to the mean. This profile is harmonic in $U$ and has boundary values $2\theta(x)/\pi$ plus a constant, where $\theta(x)$ is the total signed turning, in radians, of the tangent on the counterclockwise boundary arc from $d_0$ to $x\ne d_0$ (Theorem 23, p. 790). The boundary data have a jump at $d_0$.

## Depends on

- [Thurston’s integer domino height](thurston-dimer-height-function.md)
- [Dimer configuration and partition function on a finite weighted graph](dimer-configuration-and-partition-function.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Jordan curves in the plane](../../../Dynamics/complex-dynamics/parameter-space-of-cubic-polynomials/is-jordan-curve.md)
- [Harmonic On](../../../Analysis/not-yet-classified/amr22-problem7040/harmonic-on.md): harmonic functions on subsets of the plane, in mean-value form.
- [Asymptotics of Kenyon’s inverse Kasteleyn coupling function](kenyon-discrete-harmonic-coupling-function-asymptotics.md) (the normalized Jordan-domain kernels)

## Proof depends on

- [Kenyon’s determinantal local statistics](kenyon-local-statistics-and-inverse-kasteleyn-formula.md)
- [Asymptotics of Kenyon’s inverse Kasteleyn coupling function](kenyon-discrete-harmonic-coupling-function-asymptotics.md)

## Expansion

State and link the flat-boundary contribution for an outer reference corner, using the §6.2 lattice path with straight segments of lengths that are even multiples of $\varepsilon$ and an initial straight north-going segment of length at least $c\delta$ for a constant $c>0$ independent of the mesh. State and link the integral of the regular diagonal of $F_+=F_0+F_1$, as computed in §6.2, pp. 788–790. The regular diagonal uses the pole-subtracted form of Theorem 13, not just convergence of the inverse matrix at distinct interior points. State the transformation of that regular part under a conformal map from §6.2, pp. 789–790, and the resulting boundary-value identification of Theorem 23.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, §5.3, pp. 774–775 (approximation); §6.2, pp. 788–790 (flat-reference computation and the diagonal integral with constant $1/2$ on p. 789); Theorem 23, p. 790, including the additive constant and the discontinuity at the mark.
- R. Kenyon, [*Dominos and the Gaussian free field*](https://doi.org/10.1214/aop/1015345599), Ann. Probab. 29 (2001), 1128–1137; [author’s version, arXiv:math-ph/0002027v1](https://arxiv.org/pdf/math-ph/0002027v1), §1, Remark 1, p. 2 of the author’s version, for the same mean-height statement.
