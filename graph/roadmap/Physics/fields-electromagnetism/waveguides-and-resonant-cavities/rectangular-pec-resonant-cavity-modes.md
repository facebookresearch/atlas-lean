# Eigenmodes and eigenfrequencies of a rectangular PEC resonant cavity

Closing a rectangular PEC waveguide $[0,a]\times[0,b]$ with conducting end walls at $z = 0$ and $z = d$ quantizes longitudinal wavenumbers to $p\pi/d$, giving $\mathrm{TE}_{mnp}$ and $\mathrm{TM}_{mnp}$ cavity eigenfrequencies $\omega_{mnp} = v\sqrt{(m\pi/a)^2 + (n\pi/b)^2 + (p\pi/d)^2}$.

**Theorem.** Let $a, b, d > 0$, $\varepsilon, \mu > 0$, and $v = (\varepsilon\mu)^{-1/2}$. Consider source-free time-harmonic Maxwell fields $(\mathbf{E}, \mathbf{H})e^{-i\omega t}$ inside the rectangular PEC box $V = (0, a)\times(0, b)\times(0, d)$ subject to $\mathbf{n}\times\mathbf{E} = \mathbf{0}$ and $\mathbf{n}\cdot\mathbf{H} = 0$ on all six faces of $\partial V$.

**1. Discrete standing-wave families.** Superposing forward and backward rectangular waveguide modes with $k_z = p\pi/d$ ($p \in \mathbb{N}$) to enforce the end-wall conditions at $z = 0$ and $z = d$ yields two complete orthogonal families of nontrivial eigenmodes:

- **$\mathrm{TM}_{mnp}$ modes ($H_z \equiv 0$, $m \ge 1, n \ge 1, p \ge 0$):**

$$
E_z(x, y, z) = E_0 \sin\!\left(\frac{m\pi x}{a}\right)\sin\!\left(\frac{n\pi y}{b}\right)\cos\!\left(\frac{p\pi z}{d}\right);
$$

- **$\mathrm{TE}_{mnp}$ modes ($E_z \equiv 0$, $m, n \ge 0, (m,n) \ne (0,0), p \ge 1$):**

$$
H_z(x, y, z) = H_0 \cos\!\left(\frac{m\pi x}{a}\right)\cos\!\left(\frac{n\pi y}{b}\right)\sin\!\left(\frac{p\pi z}{d}\right).
$$

**2. Resonant frequencies and mode orthogonality.** The resonant angular frequencies of both families are

$$
\omega_{mnp} = \frac{1}{\sqrt{\varepsilon\mu}}\sqrt{\left(\frac{m\pi}{a}\right)^2 + \left(\frac{n\pi}{b}\right)^2 + \left(\frac{p\pi}{d}\right)^2} > 0.
$$

Two eigenmodes $(\mathbf{E}_\alpha, \mathbf{H}_\alpha)$ and $(\mathbf{E}_\beta, \mathbf{H}_\beta)$ with distinct eigenfrequencies $\omega_\alpha \ne \omega_\beta$ are orthogonal in energy inner product and satisfy electric–magnetic energy equipartition:

$$
\int_V \varepsilon\,\mathbf{E}_\alpha\cdot\overline{\mathbf{E}_\beta}\,dV = \int_V \mu\,\mathbf{H}_\alpha\cdot\overline{\mathbf{H}_\beta}\,dV = 0, \qquad \int_V \varepsilon|\mathbf{E}_\alpha|^2\,dV = \int_V \mu|\mathbf{H}_\alpha|^2\,dV.
$$

## Context

Canonical model of microwave and optical electromagnetic resonators, furnishing the discrete mode basis for cavity QED, accelerator cavities, and blackbody mode counting.

## Depends on

- [TE and TM modes of a rectangular PEC waveguide and nonexistence of TEM modes](rectangular-waveguide-te-and-tm-modes.md)
- [Poynting's theorem](../electrodynamics/poynting-theorem.md)

## Proof depends on

- [TE and TM modes of a rectangular PEC waveguide and nonexistence of TEM modes](rectangular-waveguide-te-and-tm-modes.md)
- [Poynting's theorem](../electrodynamics/poynting-theorem.md)

## Expansion

Enforcing $\mathbf{E}_\perp = \mathbf{0}$ at $z = 0, d$ forces $\sin(p\pi z/d)$ for $H_z$ (hence $p \ge 1$ in TE) and $\cos(p\pi z/d)$ for $E_z$ (since $\mathbf{E}_\perp \propto \partial_z\nabla_\perp E_z$, allowing $p = 0$ in TM). Self-adjointness of the curl-curl operator under PEC boundary conditions yields orthogonality for $\omega_\alpha \ne \omega_\beta$ and equipartition of electric and magnetic energies via integration by parts.

## Sources

- J. D. Jackson, *Classical Electrodynamics*, 3rd ed. (Wiley, 1999), Section 8.7, pp. 368–371.
- D. M. Pozar, *Microwave Engineering*, 4th ed. (Wiley, 2012), Section 6.3, pp. 282–288.
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. II (Basic Books, 2010), Chapter 23, [official online edition](https://www.feynmanlectures.caltech.edu/II_23.html).
