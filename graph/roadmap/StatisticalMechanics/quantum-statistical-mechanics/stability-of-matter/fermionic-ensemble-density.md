# Density and kinetic energy of a fermionic ensemble

Fix integers $N,q\ge 1$. Write $x=(r,s)$ with $r\in\mathbb R^3$ and $s\in\{1,\ldots,q\}$, and use Lebesgue measure in space and counting measure on spin. Set $X=(x_1,\ldots,x_N)$ and $H=L^2(\mathbb R^3;\mathbb C^q)$. A mixed state of $N$ fermions is a positive trace-class operator $\Gamma$ of trace one on $\bigwedge^N H$. In a spectral decomposition write

$$
\Gamma=\sum_j p_j |\Psi_j\rangle\langle\Psi_j|,\qquad p_j>0,\qquad \sum_j p_j=1,
$$

where the $\Psi_j$ are orthonormal, antisymmetric under exchange of full space-spin coordinates, and the sum is finite or countable. A pure state corresponds to one term. For finite kinetic energy require each spin component of $\Psi_j$ to be in $H^1(\mathbb R^{3N};\mathbb C)$ and, in units $\hbar^2/(2m)=1$, require

$$
T_\Gamma:=\sum_j p_j\sum_{i=1}^N\int |\nabla_{r_i}\Psi_j(X)|^2\,dX<\infty.
$$

Here $H^1$ requires both the real and imaginary parts and their first weak derivatives to be square integrable. The spatial probability density and the one-particle **number** density are respectively

$$
P_\Gamma(r_1,\ldots,r_N)=\sum_j p_j\sum_{s_1,\ldots,s_N}|\Psi_j(X)|^2,
$$

$$
\rho_\Gamma(r)=N\int_{(\mathbb R^3)^{N-1}}P_\Gamma(r,r_2,\ldots,r_N)\,dr_2\cdots dr_N.
$$

The densities have masses one and $N$, respectively. For $N=1$ the marginal involves no integration.

## Depends on

- [Many-body Coulomb Hamiltonian](many-body-coulomb-hamiltonian.md): the antisymmetric space and kinetic form, independent of the nuclear data.
- [Sobolev space $H^1$](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md): applied to each real component.
- [Trace-class operators](../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md).
- [The trace-class ideal and its trace](../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md).

## Proof depends on

- [Spectral theorem for compact self-adjoint operators](../../../Analysis/operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md): decomposition on the support of the state.
- [Monotone convergence](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): nonnegative sums of densities.

## Sources

- M. Lewin, E. H. Lieb and R. Seiringer, [*Universal Functionals in Density Functional Theory*](https://arxiv.org/abs/1912.10424v4), review chapter, arXiv:1912.10424v4, pp. 2–3 (notation), §§2.1–2.2, (3), (6), (8)–(10), §4.1, (31) and §5.1, (56). The authors use $-\Delta/2$; $T_\Gamma$ here counts twice their kinetic energy.
