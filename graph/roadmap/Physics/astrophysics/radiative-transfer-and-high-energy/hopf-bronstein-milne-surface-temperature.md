# Hopf–Bronstein surface temperature of the Milne problem

For a semi-infinite gray atmosphere in radiative equilibrium the temperature profile is governed by the Milne integral equation. Its exact solution shows that the boundary value of the Hopf function is exactly $1/\sqrt{3}$, so the surface temperature is exactly $(\sqrt{3}/4)^{1/4}$ times the effective temperature, rather than the Eddington-approximation value $2^{-1/4}$.

Setting: plane-parallel, static, semi-infinite atmosphere with optical depth $\tau \ge 0$; gray opacity; local thermodynamic equilibrium with source function $S = \sigma T^4/\pi$; radiative equilibrium with constant net flux $F = \sigma T_{\rm eff}^4$; no incident radiation at $\tau = 0$. The source function solves the Milne equation

$$
S(\tau) = \frac{1}{2}\int_0^\infty E_1(|t - \tau|)\,S(t)\,dt, \qquad E_1(x) = \int_1^\infty \frac{e^{-xw}}{w}\,dw ,
$$

and the Hopf function $q$ is defined by $T^4(\tau) = \frac{3}{4}T_{\rm eff}^4\,[\tau + q(\tau)]$.

**Theorem (Hopf 1930; Bronstein 1929).** The Milne equation has, up to a constant factor, exactly one nonnegative solution of at most linear growth, and for the normalization above its Hopf function is continuous and increasing on $[0,\infty)$ with

$$
q(0) = \frac{1}{\sqrt{3}}, \qquad \lim_{\tau\to\infty} q(\tau) = q(\infty) \approx 0.7104 .
$$

Consequently the boundary temperature is

$$
T(0) = \left(\frac{\sqrt{3}}{4}\right)^{1/4} T_{\rm eff} \approx 0.811\,T_{\rm eff}.
$$

## Depends on

- [Gray atmosphere in the Eddington approximation](../radiation-and-observation/gray-atmosphere-in-the-eddington-approximation.md)
- [Well-posedness of radiative transfer in a scattering gray slab](../../../Analysis/partial-differential-equations/radiative-transfer-in-a-gray-slab/well-posedness-of-radiative-transfer-in-a-scattering-gray-slab.md)

## Proof depends on

- [Well-posedness of radiative transfer in a scattering gray slab](../../../Analysis/partial-differential-equations/radiative-transfer-in-a-gray-slab/well-posedness-of-radiative-transfer-in-a-scattering-gray-slab.md)
- [Ambartsumian–Chandrasekhar H-function invariance](ambartsumian-chandrasekhar-h-function.md)

## Expansion

1. Derive the Milne equation from the gray transfer equation, radiative equilibrium and the boundary condition of no incident radiation.
2. Prove flux conservation, $\frac{d}{d\tau}\int_{-1}^1 I\mu\,d\mu = 0$, and the $K$-integral identity that fixes the linear growth of $S$.
3. Prove existence and uniqueness of the solution of linear growth, for example by Wiener–Hopf factorization of the kernel symbol $1 - \frac{\arctan k}{k}$.
4. Express the emergent intensity through the conservative H-function, $I(0,\mu) = \frac{\sqrt{3}}{4}\frac{F}{\pi}H(\mu)$, and use the moment identity $\int_0^1 H(\mu)\mu\,d\mu = 2/\sqrt{3}$.
5. Deduce $S(0) = \frac{\sqrt{3}}{4}\frac{F}{\pi}$, hence $q(0) = 1/\sqrt{3}$ and the boundary temperature.
6. Prove monotonicity of $q$ and evaluate $q(\infty)$ from the Hopf integral formula.

## Sources

- E. Hopf, "Remarks on the Schwarzschild–Milne model of the outer layers of a star", Monthly Notices of the Royal Astronomical Society 90 (1930), 287–293, doi:10.1093/mnras/90.3.287. Exact boundary value of the Hopf function.
- M. Bronstein, notes in Zeitschrift für Physik 58 (1929), 696 and 59 (1929), 144. Independent derivation of the boundary temperature relation.
- E. Hopf, Mathematical Problems of Radiative Equilibrium, Cambridge Tracts in Mathematics and Mathematical Physics No. 31, Cambridge University Press, Cambridge, 1934. Existence, uniqueness and properties of the Milne solution.
- S. Chandrasekhar, Radiative Transfer, Clarendon Press, Oxford, 1950; reprinted by Dover, New York, 1960. Exact solution of the Milne problem via the H-function.
