# Second-order electron mass shift with Feynman's relativistic convergence factor

With Feynman’s pole prescription and energy contour, multiplying each virtual photon propagator $k^{-2}$ by $C(k^2) = -\lambda^2/(k^2 - \lambda^2)$ gives a finite on-shell second-order mass shift of $m(e^2/2\pi)(3\ln(\lambda/m) + \tfrac34)$ up to terms that vanish as $\lambda/m \to \infty$.

**Convergence factor.** For $\lambda > 0$, Feynman's regulated photon propagator is

$$
\frac{C(k^2)}{k^2} = -\frac{\lambda^2}{k^2\,(k^2 - \lambda^2)} = \frac{1}{k^2} - \frac{1}{k^2 - \lambda^2},
$$

a difference of a massless and a mass-$\lambda$ propagator, with the poles fixed by $k^2 \to k^2 + i\delta$, $\delta \to 0^+$ (equivalently, $\lambda^2$ has an infinitesimal negative imaginary part). It depends on $k$ only through $k^2 = k_4^2 - k_1^2 - k_2^2 - k_3^2$, and it is $O(|k^2|^{-2})$ as $|k^2| \to \infty$, precisely $|C(k^2)/k^2| \le 2\lambda^2/|k^2|^2$ for real $|k^2| \ge 2\lambda^2$, against $|k^2|^{-1}$ without the factor; after the Wick rotation $k_4 = i k_{E,4}$ this is $O(|k_E|^{-4})$. It does not decay in every direction of real Minkowski momentum: on the shell $k^2 = 2\lambda^2$, for example $k = (\sqrt{n^2 + 2\lambda^2}, n, 0, 0)$ with $n \to \infty$, it stays equal to $-1/(2\lambda^2)$. Feynman's statement is that $C(k^2)$ falls off at least as rapidly as $1/k^2$ (Sec. 5, p. 776).

**Theorem (to be stated in full).** Let $m > 0$, $\lambda > 0$, and let

$$
\Sigma_\lambda(p) = \frac{e^2}{\pi i} \int \gamma_\mu\, (\not p - \not k - m)^{-1}\, \gamma^\mu\, \frac{C(k^2)}{k^2}\, d^4k ,
$$

with Feynman's measure $d^4k = (2\pi)^{-2}\, dk_1\,dk_2\,dk_3\,dk_4$ (Appendix, p. 785) and the pole prescriptions of the pole-prescription page for both the electron and the photon factors, the integral being evaluated as in Feynman's Appendix: the $k_4$ integration first, by contour, with the masses carrying infinitesimal negative imaginary parts, then the spatial components (p. 785, the derivation of Eq. (10a)). Then the integral so evaluated is finite, and for every spinor $u$ with $\not p u = m u$, $p^2 = m^2$,

$$
\Sigma_\lambda(p)\, u = \Delta m(\lambda)\, u, \qquad \Delta m(\lambda) = m\,\frac{e^2}{2\pi}\left( 3 \ln\frac{\lambda}{m} + \frac34 \right) + m\,e^2\, r(\lambda/m),
$$

where $r(x) \to 0$ as $x \to \infty$.

Units: $\hbar = c = 1$ and Feynman's $e^2 = e^2/\hbar c \approx 1/137$. This is a fixed-order statement about one regulated Feynman integral, not a claim that interacting QED with a finite cutoff exists. Here the factor sits on the photon line only; Feynman notes (Sec. 7) that putting such factors on the electron lines of a closed loop loses gauge invariance.

## Depends on

- [Feynman's pole prescription sends positive energies forward and negative energies backward in time](feynman-pole-prescription.md)

## Proof depends on

- [Feynman's pole prescription sends positive energies forward and negative energies backward in time](feynman-pole-prescription.md)

## Expansion

This node is to be broken down. A good expansion adds pages for: (i) Feynman parametrization $1/(AB) = \int_0^1 dx\,[xA + (1-x)B]^{-2}$ for complex $A, B$ off a cut; (ii) the Minkowski momentum integrals $\int d^4k\,(k^2 - L + i\delta)^{-n}$ for $n = 2, 3$ (Feynman's Appendix A gives the formulas he uses), evaluated with a stated contour prescription and, where ultraviolet regularisation is required, a subtraction or cutoff (a Wick rotation alone does not regularise the logarithmic $n=2$ case); (iii) the Dirac-matrix contractions $\gamma_\mu \gamma^\mu = 4$ and $\gamma_\mu \not a\, \gamma^\mu = -2\not a$, which follow from the Clifford relation; and (iv) the large-$\lambda$ asymptotics of the resulting parametric integral, with an explicit bound on $r$. Feynman's intermediate result for the matrix, his Eq. (20), is $(e^2/2\pi)[4m(\ln(\lambda/m) + \tfrac12) - \not p(\ln(\lambda/m) + \tfrac54)]$ up to terms of order $m/\lambda$; on $\not p u = mu$ it gives Eq. (21). Acceptance: the proof must recover both Eq. (21) constants for this $C$, and name the hypotheses under which the $\delta \to 0^+$ limits and the $k$ integration commute.

- Prove that for complex numbers $a,b$ with $xa+(1-x)b\neq0$ for every $x\in[0,1]$, $\frac{1}{ab}=\int_0^1\frac{dx}{(xa+(1-x)b)^2}$ (stated without proof in Feynman, 1949, Appendix, Eq. (14a)).
- Prove that for every complex $L$ with small negative imaginary part, with $d^4k=(2\pi)^{-2}\,dk_1\,dk_2\,dk_3\,dk_4$ and $k^2=k_4^2-k_1^2-k_2^2-k_3^2$, the integral $\int(k^2-L)^{-3}\,d^4k$, taken first over $k_4$ by contour, equals $(8iL)^{-1}$ (Feynman, 1949, Appendix, Eq. (10a)).
- Prove that the Dirac matrices satisfy $\gamma_\mu\gamma^\mu=4$ and $\gamma_\mu\not a\,\gamma^\mu=-2\not a$ for every four-vector $a$ (stated without proof in Feynman, 1949, Appendix, Eq. (4a)).

## Sources

- R. P. Feynman, "Space-Time Approach to Quantum Electrodynamics", Physical Review 76 (1949), 769–789: Sec. 5, convergence factor Eqs. (16)–(17), the pole rule $k^2 \to k^2 + i\delta$, the falloff of $C(k^2)$ and the choice $C(k^2) = -\lambda^2/(k^2 - \lambda^2)$, p. 776; self-energy Eqs. (19)–(20), p. 776; mass shift Eq. (21), p. 777; convergence factors on closed loops and gauge invariance, Sec. 7, p. 779; Appendix, the measure $d^4k$ and Eqs. (8a)–(10a), p. 785. https://doi.org/10.1103/PhysRev.76.769. Open copy of the published article in the author's institutional repository: https://authors.library.caltech.edu/records/ppc9p-p4r89
- R. P. Feynman, "Relativistic Cut-Off for Quantum Electrodynamics", Physical Review 74 (1948), 1430–1438 (the cutoff the 1949 paper uses). https://doi.org/10.1103/PhysRev.74.1430
