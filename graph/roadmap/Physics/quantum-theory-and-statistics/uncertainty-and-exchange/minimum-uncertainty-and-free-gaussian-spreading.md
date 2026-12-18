# Minimum uncertainty and free spreading of a Gaussian packet

A Gaussian wave packet makes the product of its position and momentum spreads exactly $\hbar/2$, the Gaussians are the only equality cases of the position–momentum inequality, and under free motion the position spread grows as $\sqrt{\sigma^2 + (\hbar t/(2m\sigma))^2}$ while the momentum spread stays fixed.

**Theorem.** Let $\hbar, m, \sigma > 0$ and $x_0, p_0 \in \mathbb R$, and let

$$
\psi_0(x) = (2\pi\sigma^2)^{-1/4} \exp\!\Big( -\frac{(x - x_0)^2}{4\sigma^2} + \frac{i p_0 x}{\hbar} \Big) .
$$

Work in $L^2(\mathbb R,dx)$, using the Schwartz space $\mathcal S(\mathbb R)$ as a common domain for the position operator $(Q\psi)(x)=x\psi(x)$, the momentum operator $P=-i\hbar\,d/dx$, and their squares. These operators need not be bounded on $L^2$. For a unit vector on this domain put $\langle F\rangle_\psi=\int_{\mathbb R}\overline{\psi(x)}(F\psi)(x)\,dx$ and $\Delta F=(\langle F^2\rangle-\langle F\rangle^2)^{1/2}$. Write $\langle x\rangle,\Delta x$ for the mean and spread of $Q$, and $\langle p\rangle,\Delta p$ for those of $P$. At time $t$, $\Delta x(t)$ is the spread of $Q$ in the state $\psi(t)$.

1. $\|\psi_0\|_{L^2} = 1$, $\langle x \rangle = x_0$, $\Delta x = \sigma$, $\langle p \rangle = p_0$ and $\Delta p = \hbar/(2\sigma)$; so $\Delta x\, \Delta p = \hbar/2$.
2. For a Schwartz function $f$, equality holds in [Heisenberg's uncertainty principle about the mean position](../../../Analysis/harmonic-analysis/fourier-transform/uncertainty-principles/heisenberg-uncertainty-principle/heisenberg-uncertainty-centered.md), $\big(\int|f|^2\big)^2 = 4 \int (x - \mu)^2|f|^2 \int |f'|^2$, if and only if $f = 0$ or $f(x) = C e^{-a(x - \mu)^2}$ for some $C \in \mathbb C \setminus \{0\}$ and $a > 0$, where $\mu$ is the mean position of $f$.
3. Let $\psi(t)$ be the free evolution of $\psi_0$, defined through the Fourier transform in the angular wavenumber $k$, $\widehat f(k) = (2\pi)^{-1/2} \int f(x)\, e^{-ikx}\, dx$, by $\widehat{\psi(t)}(k) = e^{-i\hbar k^2 t/(2m)}\, \widehat{\psi_0}(k)$; in the convention $\mathcal F f(\xi) = \int f(x)\, e^{-2\pi i x \xi}\, dx$, where $k = 2\pi\xi$, the same evolution is $\mathcal F \psi(t)(\xi) = e^{-2\pi^2 i \hbar \xi^2 t/m}\, \mathcal F \psi_0(\xi)$. Either way $i\hbar\, \partial_t \psi = -\frac{\hbar^2}{2m} \partial_x^2 \psi$. Then for every $t \in \mathbb R$

$$
|\psi(t, x)|^2 = \frac{1}{\sqrt{2\pi}\, \sigma_t} \exp\!\Big( -\frac{(x - x_0 - p_0 t/m)^2}{2\sigma_t^2} \Big), \qquad \sigma_t^2 = \sigma^2 + \Big( \frac{\hbar t}{2m\sigma} \Big)^2 ,
$$

the wavenumber density $|\widehat{\psi(t)}(k)|^2$ is independent of $t$. With momentum $p=\hbar k$ its density with respect to $dp$ is $|\widehat{\psi(t)}(p/\hbar)|^2/\hbar$, also independent of $t$. Moreover $\Delta x(t)\, \Delta p = \frac{\hbar}{2}\sqrt{1 + (\hbar t/(2m\sigma^2))^2}$, which equals $\hbar/2$ only at $t = 0$.

Part 2 concerns the uncentered momentum $\int|f'|^2$ of the linked inequality, so its equality cases carry no phase; the centered form, with $\Delta p$ in place of $\big(\int |f'|^2\big)^{1/2}$, has the equality cases $C e^{-a(x - \mu)^2 + ibx}$, $b \in \mathbb R$, which are the packets of part 1.

## Depends on

- [Heisenberg's uncertainty principle about the mean position](../../../Analysis/harmonic-analysis/fourier-transform/uncertainty-principles/heisenberg-uncertainty-principle/heisenberg-uncertainty-centered.md): the inequality whose equality cases part 2 identifies

## Proof depends on

- [Heisenberg's uncertainty principle about the mean position](../../../Analysis/harmonic-analysis/fourier-transform/uncertainty-principles/heisenberg-uncertainty-principle/heisenberg-uncertainty-centered.md): its proof by integration by parts and the Cauchy–Schwarz inequality, whose equality condition $f' = -2a(x - \mu)f$ with $a > 0$ gives part 2

## Expansion

Parts 1 and 3 are Gaussian integrals: Mathlib's `integral_gaussian`, `integral_cexp_quadratic` and the Fourier transform of a Gaussian, [`fourier_gaussian_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean), at the linked revision, give the moments and the evolved packet, whose exponent has the complex width $\sigma^2 + i\hbar t/(2m)$. For part 2, the linked proof writes $\int |f|^2 = -2\operatorname{Re}\int (x - \mu)\overline f f'$ and applies Cauchy–Schwarz; equality forces $f' = \lambda (x - \mu) f$ with $\lambda$ real and negative, whose Schwartz solutions are the stated Gaussians. Integrability and square-integrability of Gaussians in Physlib at the linked revision are `gaussian_integrable` and `gaussian_memHS` in [`Physlib/QuantumMechanics/HilbertSpaces/OneDimension/Gaussians.lean`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/HilbertSpaces/OneDimension/Gaussians.lean).

## Sources

K. K. Likharev, [*Essential Graduate Physics: Quantum Mechanics*, §2.2, “Free particle: Wave packets”](https://phys.libretexts.org/Bookshelves/Quantum_Mechanics/Essential_Graduate_Physics_-_Quantum_Mechanics_%28Likharev%29/02%3A_1D_Wave_Mechanics/2.02%3A_Free_Particle-_Wave_Packets), Eqs. (39), (41) and (42): the free-particle width and the Fourier pair with angular wavenumber $k$. Splitting the normalization symmetrically between the transforms does not change the time multiplier. Substituting $k=2\pi\xi$ changes its exponent by $4\pi^2$.

Support (read for this page):

- "Uncertainty principle", *Wikipedia*, revision 1387367057, section "Proof of the Kennard inequality using wave mechanics" ([permanent link](https://en.wikipedia.org/w/index.php?title=Uncertainty_principle&oldid=1387367057)): Cauchy–Schwarz with equality exactly for linearly dependent factors, and Gaussian states saturating the Kennard bound.
- "Wave packet", *Wikipedia*, revision 1360328585, section "Gaussian wave packets in quantum mechanics" ([permanent link](https://en.wikipedia.org/w/index.php?title=Wave_packet&oldid=1360328585)): free evolution of a Gaussian packet and the growth of its width.

Attribution (originals were not consulted; cited for attribution only):

- W. Heisenberg, "Über den anschaulichen Inhalt der quantentheoretischen Kinematik und Mechanik", *Zeitschrift für Physik* 43 (1927), 172–198, [doi:10.1007/BF01397280](https://doi.org/10.1007/BF01397280)
- E. H. Kennard, "Zur Quantenmechanik einfacher Bewegungstypen", *Zeitschrift für Physik* 44 (1927), 326–352, [doi:10.1007/BF01391200](https://doi.org/10.1007/BF01391200)

Scope: the equality characterization in the form of the linked Atlas inequality is a proposed specialization of the support's Cauchy–Schwarz equality case, unverified against the original texts.
