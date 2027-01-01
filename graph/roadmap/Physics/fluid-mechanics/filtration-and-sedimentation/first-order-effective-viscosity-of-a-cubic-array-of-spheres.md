# First-order effective viscosity of a cubic array of spheres

For an infinite cubic array of rigid unit spheres of spacing $L>4$, the first-order increment in the effective viscosity, normalized by the fluid viscosity, is $\tfrac52\phi$ in every strain direction. Here $\phi=4\pi/(3L^3)$ is the actual fraction of a period cell occupied by a sphere. The result concerns a periodic medium, not a lattice cut off at the wall of a finite container.

**Setting.** Let $Q_L=[-L/2,L/2)^3$ be a period cell and $I$ the union of the open unit balls centered on $L\mathbb Z^3$. On the real symmetric trace-free $3\times3$ matrices use the Frobenius inner product $E:F=\operatorname{tr}(E^{\mathsf T}F)$. Write $D\psi=(\nabla\psi+\nabla\psi^{\mathsf T})/2$. Define the normalized effective viscosity operator $\bar B_L$ by its quadratic form

$$
E:\bar B_L E=\inf_\psi\frac{1}{L^3}\int_{Q_L}|D\psi+E|^2\,dx.
$$

The infimum is over $L\mathbb Z^3$-periodic $H^1_{\mathrm{loc}}(\mathbb R^3;\mathbb R^3)$ fields with zero cell mean, $\nabla\cdot\psi=0$, and $D\psi+E=0$ almost everywhere on $I$. The last condition makes the velocity $Ex+\psi(x)$ rigid inside each particle; the particles are free to translate and rotate, not held fixed. The mean condition only fixes an additive constant. With no inclusions the quadratic form is $|E|^2$; with fluid viscosity $\eta>0$ and $E\ne0$, the effective viscosity in direction $E$ is $\eta(E:\bar B_L E)/|E|^2$.

**Theorem (periodic specialization of Duerinckx and Gloria).** There is a constant $C$ independent of $L$ such that for every $L>4$,

$$
\left\|\bar B_L-\left(1+\tfrac52\phi\right)\mathrm{Id}\right\|_{\mathrm{op}}
\le C L^{-6}\log(2+L^3).
$$

Here $\mathrm{Id}$ is the identity on symmetric trace-free matrices. The error is $O(\phi^2\lvert\log\phi\rvert)$ as $L\to\infty$. This is a dilution limit of the cell-defined effective tensor, not an estimate for a fixed finite number of spheres.

## Remarks

Duerinckx and Gloria allow periodic sets by replacing expectation with the average over one period (footnote 2). Equivalently, give the lattice a uniform random translation modulo $L\mathbb Z^3$. All shapes are the same unit ball, so the independent-shapes assumption is satisfied. The regularity and uniform-separation assumptions hold with parameter $1$: the spheres have unit radius and the balls of radius $2$ about distinct centers are disjoint for $L>4$.

The one-point intensity is $\lambda=L^{-3}$. In the supremum norm the minimum center separation is $L$. Each half-open axis-aligned cube of side $L$ contains exactly one center. Thus the distinct-pair count in Eq. (1.14) is at most one, and is one for two cubes translated from one another by a nonzero lattice vector. This gives $\lambda_2=L^{-6}$. Theorem 1 bounds the interaction error by $C\lambda_2\log(2+\lambda/\lambda_2)$; Proposition 2 gives $(3+2)\phi\,\mathrm{Id}/2$ for the single-particle term. Neither step requires identifying the volume of a bounded container with a number of whole lattice cells.

## Depends on

- [Effective viscosity tensor of a suspension of rigid particles](effective-viscosity-tensor-of-a-rigid-suspension.md)

## Proof depends on

- [Einstein's formula with an interaction error under uniform separation](einstein-formula-error-under-uniform-separation.md)
- [Einstein's first-order coefficient for independent particle shapes](first-order-einstein-coefficient-for-independent-shapes.md)
- [Effective viscosity of a dilute suspension of rigid spheres](effective-viscosity-of-a-dilute-suspension-of-spheres.md): the isolated-sphere Stokes solution supplies the first-order coefficient, not the interaction error.

## Sources

- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7). In [arXiv:2008.03837v3](https://arxiv.org/abs/2008.03837v3), see Eqs. (1.2) and (1.24) for the normalized effective tensor, Assumption (Hρ) and footnote 2 for the periodic case, Eqs. (1.11), (1.13)–(1.14) for the intensities, and Section 2.1, Theorem 1, Eq. (2.4) (uniform separation), and Proposition 2, Eq. (2.8) (spheres). The lattice intensities above specialize those results to the cubic array.
