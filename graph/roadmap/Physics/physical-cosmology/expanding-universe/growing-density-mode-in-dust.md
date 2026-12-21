# Growing density mode in the matter era

Use the Einstein–de Sitter background: flat spatial sections, expanding dust, cosmological constant $\Lambda=0$ and Big Bang at $t=0$. For cosmic time $t>0$ let $a(t)=A t^{2/3}$ with $A>0$, $H=\dot a/a$ and $\bar\rho(t)=1/(6\pi G t^2)$, where $G>0$ denotes the gravitational constant.

Fix a comoving wavevector $k\in\mathbb R^3\setminus\{0\}$ and a twice continuously differentiable amplitude $D:(0,\infty)\to\mathbb C$. Suppose $\delta(t,x)=D(t)e^{i k\cdot x}$, with $x\in\mathbb R^3$ comoving and $i^2=-1$, solves the [linear Newtonian contrast equation](hubble-damping-of-density-contrast.md) with $c_s^2=0$ (pressureless matter). For a complex mode, require the equation separately for its real and imaginary parts. Then, with dots denoting time derivatives,

$$
\ddot D+2H\dot D-4\pi G\bar\rho D=0.
$$

A growing solution is $D_+(t)=a(t)$: the amplitude increases in proportion to $t^{2/3}$.

## Depends on

- [Hubble damping of the linear density contrast](hubble-damping-of-density-contrast.md): the scalar equation with vanishing sound speed.
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Value of the complex exponential at zero](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md): evaluating the plane wave at $x=0$.
- [Derivative of a power law on positive arguments](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)

## Related reading

- [Newtonian derivation of the Friedmann equation](newtonian-derivation-of-the-friedmann-equation.md): a shell model for the flat dust background specified here.

## Sources

- C. G. Tsagas, A. Challinor and R. Maartens, [*Relativistic cosmology and large-scale structure*](https://arxiv.org/pdf/0705.4397v3#page=54), Physics Reports 465 (2008), 61–147, authors' in-press manuscript [arXiv:0705.4397v3](https://arxiv.org/abs/0705.4397v3) (3 July 2008), §3.2.3, pp. 53–54, (3.2.18), (3.2.24) and the comparison with Newtonian growth. For flat dust with $\Lambda=0$ the growing term scales as $a$; here $D_+/a=1$. Their convention $8\pi G=1$ (p. 10, note 1) gives $8\pi G\bar\rho=4/(3t^2)$.
- P. Coles and K. Spencer, [*A Wave-Mechanical Approach to Cosmic Structure Formation*](https://arxiv.org/pdf/astro-ph/0212433v2#page=3), MNRAS 342 (2003), 176, [accepted manuscript](https://arxiv.org/abs/astro-ph/0212433v2), §2.1, p. 2, the definition of $\Omega$ after (4); §2.3, p. 3, (19) and the flat dust solutions immediately following it. The coefficient $3\Omega H^2/2$ is written as $4\pi G\bar\rho$.
- For comparison, P.-H. Chavanis, [*Growth of perturbations in an expanding universe with Bose-Einstein condensate dark matter*](https://arxiv.org/pdf/1103.2698v1#page=7), preprint arXiv:1103.2698v1, §3, p. 4, (22)–(23); §5, p. 6, (43); §7, p. 7, (54)–(56), with $\hbar=c_s=0$. Publisher copy: Astronomy & Astrophysics 537 (2012), A127 (not read; unverified).
- D. Tong, [*Cosmology*](https://davidtong.org/pdfs/teaching/cosmology/cosmo.pdf#page=147), Cambridge, Michaelmas 2019, PDF dated 11 May 2026, §3.1.4, pp. 141–142, (3.30)–(3.31). Tong drops the pressure term at long wavelengths; here that term is zero by hypothesis. His energy density divided by the squared light speed is $\bar\rho$ here.
