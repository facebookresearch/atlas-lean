# Nonvanishing of the Mie denominators for a passive sphere

Let $n\ge1$ be an integer, $x>0$ real, and $m\ne0$ complex. Assume $\operatorname{Im}(m^2)\ge0$, the passive permittivity condition for a nonmagnetic sphere with time dependence $e^{-i\omega t}$ at positive angular frequency $\omega$. With $i^2=-1$, use $\psi_n(z)=zj_n(z)$ and $\xi_n(z)=z(j_n(z)+i y_n(z))$, where $j_n,y_n$ are the spherical Bessel and Neumann functions. Then both matching denominators are nonzero:

$$
\begin{aligned}
m\psi_n(mx)\xi_n'(x)-\xi_n(x)\psi_n'(mx)&\ne0,\\
\psi_n(mx)\xi_n'(x)-m\xi_n(x)\psi_n'(mx)&\ne0.
\end{aligned}
$$

Each prime differentiates in the function's own argument. No sign restriction on $\operatorname{Re}m$ or $\operatorname{Im}m$ is imposed separately.

## Depends on

- [Order-one vector spherical waves](order-one-vector-spherical-waves.md)
- [Complex derivative at a point](../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/complex-derivative.md)

## Proof depends on

- [Wronskian of the regular and singular Riccati–Bessel factors](riccati-bessel-wronskian.md)
- [An entire solution pair for the free radial equation](../../../Analysis/special-functions/bessel-functions/energy-normalized-free-radial-solutions/an-entire-solution-pair-for-the-free-radial-equation.md)
- [Origin normalization of the entire free radial solution](../../../Analysis/special-functions/bessel-functions/energy-normalized-free-radial-solutions/origin-normalization-of-the-entire-free-radial-solution.md)

## Expansion

Check the source for the outgoing branch and the time convention. Compare the outgoing flux with each of the two internal fluxes, including the lossless case without dividing by the boundary value of the regular wave.

## Sources

- C. F. Bohren and D. R. Huffman, *Absorption and Scattering of Light by Small Particles*, Wiley (1983), DOI 10.1002/9783527618156. The result is derived here using the linked radial conventions.
