# Vacuum persistence amplitude of a linearly forced harmonic oscillator

A quantum harmonic oscillator of frequency $\omega$, driven by a force $\gamma(t)$ that acts only for a finite time, returns to its ground state with amplitude $\exp\!\big(-\tfrac{1}{4\omega}\iint e^{-i\omega|t-s|}\gamma(t)\gamma(s)\,dt\,ds\big)$, up to the free phase.

**Setting.** Units $\hbar = 1$, unit mass. Let $\omega > 0$, let $a$ and $a^\dagger$ be the annihilation and creation operators of the oscillator on $L^2(\mathbb{R})$, $q = (a + a^\dagger)/\sqrt{2\omega}$, and let $\varphi_0$ be the normalized ground state of $H_0 = \omega(a^\dagger a + \tfrac12)$. Let $\gamma : \mathbb{R} \to \mathbb{R}$ be continuous and zero outside $[t', t'']$, and let $U(t'', t')$ be the unitary propagator of the time-dependent Hamiltonian

$$
H(t) = H_0 - \gamma(t)\, q ,
$$

which corresponds to the Lagrangian $\tfrac12(\dot q^2 - \omega^2 q^2) + q\,\gamma(t)$.

**Theorem.**

$$
e^{\,i\omega(t'' - t')/2}\, \langle \varphi_0, U(t'', t')\,\varphi_0 \rangle = \exp\!\left( -\frac{1}{4\omega} \int_{\mathbb{R}}\int_{\mathbb{R}} e^{-i\omega|t - s|}\, \gamma(t)\,\gamma(s)\, dt\, ds \right).
$$

The left factor removes the free ground-state phase (Feynman's footnote 8 attaches it to the states instead). The modulus of the right side is $\exp\!\big(-\tfrac{1}{4\omega}\,|\hat\gamma(\omega)|^2\big) \le 1$ with $\hat\gamma(\omega) = \int e^{-i\omega t}\gamma(t)\,dt$, so the probability of staying in the ground state is $\exp\!\big(-|\hat\gamma(\omega)|^2/(2\omega)\big)$.

## Sources

- R. P. Feynman, "Mathematical Formulation of the Quantum Theory of Electromagnetic Interaction", Physical Review 80 (1950), 440–457, Sec. 3, "Forced harmonic oscillator": the Lagrangian $\tfrac12(\dot q^2 - \omega^2 q^2)$ with interaction $q(t)\gamma(t)$ and Eqs. (7)–(12), p. 442; Eq. (13), the ground-state result $G_{00}$ and Eq. (14), $G_{00} = \exp\big(-\tfrac{1}{4\omega}\int_{-\infty}^{\infty}\int_{-\infty}^{\infty} \exp(-i\omega|t - s|)\gamma(t)\gamma(s)\,dt\,ds\big)$ for $\gamma$ zero outside $[t', t'']$, Eq. (15) and footnote 8 on the phase factors of the states, p. 443. https://doi.org/10.1103/PhysRev.80.440. Open copy of the published article (a scan of the journal pages) in the author's institutional repository: https://authors.library.caltech.edu/records/mqnnb-fhs21 (pp. 442–443 are pages 3–4 of the file)
- R. P. Feynman, "Space-Time Approach to Non-Relativistic Quantum Mechanics", Reviews of Modern Physics 20 (1948), 367–387 (the paper the 1950 paper calls C, footnote 3, p. 440, and cites for the forced-oscillator kernel, Eq. (12)). https://doi.org/10.1103/RevModPhys.20.367
- M. Srednicki, *Quantum Field Theory*, Cambridge University Press (2007), [doi:10.1017/CBO9780511813917](https://doi.org/10.1017/CBO9780511813917). In the [author's prepublication draft](https://web.physics.ucsb.edu/~mark/qft.html), Ch. 7, Eqs. (7.1)–(7.3) give the unit-mass driven oscillator, (7.9)–(7.11) the vacuum amplitude normalized to one for zero drive, and (7.14) the Green's function.
