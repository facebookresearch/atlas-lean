# Maxwell fields for a homogeneous sphere

For a nonmagnetic sphere of radius $a>0$ in vacuum, take a unit linearly polarized plane wave of angular frequency $\omega>0$, wavenumber $k>0$ and size parameter $x=ka$. Let $m\ne0$ be the relative index, $m^2=\varepsilon_r$ the relative permittivity and $\operatorname{Im}m\ge0$. Use $e^{-i\omega t}$ at time $t$, with $i^2=-1$, no surface sources and the incident wave along positive $z$ polarized along $x$. With $r$ the distance from the center, the target is a unique Maxwell solution with regular internal waves at $mkr$, the incident field plus outgoing scattered waves at $kr$ outside, and continuous tangential electric and magnetic fields at $r=a$.

For $r>a$ the proposed scattered electric field is

$$
\mathbf E_{\rm sca}=\sum_{n=1}^\infty A_n\big(i a_n\mathbf N_{e1n}^{(3)}(kr)-b_n\mathbf M_{o1n}^{(3)}(kr)\big),
\qquad A_n=\frac{i^n(2n+1)}{n(n+1)}.
$$

The range of validity of uniqueness and nonvanishing of both matching denominators is part of the problem. Distinguish $\operatorname{Im}m\ge0$ from the passivity requirement $\operatorname{Im}(m^2)\ge0$ when the real part of the index is not specified.

## Depends on

- [Order-one vector spherical waves](order-one-vector-spherical-waves.md): both radial branches and the two polarizations.
- [Multipoles of a linearly polarized plane wave](multipoles-of-a-linearly-polarized-plane-wave.md): incident fields and prefactor.
- [Mie coefficients from nonsingular matching](mie-coefficients-from-nonsingular-matching.md): candidate electric and magnetic coefficients wherever both denominators are nonzero.
- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): ordered convergence of the components, separating real and imaginary parts.

## Proof depends on

- [Angular orthogonality in the Mie expansion](angular-orthogonality-in-the-mie-expansion.md): polar projections of the tangential traces.
- [An entire solution pair for the free radial equation](../../../Analysis/special-functions/bessel-functions/energy-normalized-free-radial-solutions/an-entire-solution-pair-for-the-free-radial-equation.md): radial differential equation and independent solutions.
- [Poynting's theorem](../electrodynamics/poynting-theorem.md): the energy balance for the uniqueness argument.
- [Nonvanishing of the Mie denominators for a passive sphere](passive-sphere-matching-denominators.md): both determinants at each degree when $\operatorname{Im}(m^2)\ge0$.

## Expansion

The passive denominator estimate concerns one degree at a time. It does not imply convergence or uniqueness of the full field. For example, $m=-1+i$ has $\operatorname{Im}m>0$ but $m^2=-2i$. Test for exceptional parameters outside the passive range separately.

Check the sources for the incident normalization, material hypotheses and outgoing convention. Verify the curl equations, regularity at the center, angular completeness and radiation condition. Construct the interior field, justify the traces and termwise operations, derive the two matching systems and establish uniqueness for the stated material domain.

## Sources

- A. Lakhtakia and T. G. Mackay, [*Electromagnetic scattering by homogeneous, isotropic, dielectric-magnetic sphere with topologically insulating surface states*](https://arxiv.org/pdf/2003.12963v1), JOSA B 33 (2016), 603–609, arXiv:2003.12963v1, §§2.1–2.5, pp. 2–5, (1)–(25), and §2.10, p. 7, (35)–(37), for the field expansions and matching convention with zero surface admittance and unit relative permeability, not a nonvanishing proof for the entire index range.
- G. Mie, [*Beiträge zur Optik trüber Medien, speziell kolloidaler Metallösungen*](https://doi.org/10.1002/andp.19083300302), Annalen der Physik 330 (1908), pp. 377–445 (not read; unverified).
- C. F. Bohren and D. R. Huffman, [*Absorption and Scattering of Light by Small Particles*](https://doi.org/10.1002/9783527618156), Wiley (1983), ch. 4, §§4.3–4.4 (not read; unverified).
