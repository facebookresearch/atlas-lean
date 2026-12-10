# Rutherford scattering cross section

For a uniform beam of point charges deflected by a fixed Coulomb centre, the differential cross section is $(b/4)^2 \csc^4(\varphi/2)$, and in a thin foil where large deflections are single the fraction deflected beyond $\varphi$ is $\tfrac{\pi}{4} n t\, b^2 \cot^2(\varphi/2)$.

Use the setting of [the deflection angle in a Coulomb field](deflection-angle-and-closest-approach-in-a-repulsive-coulomb-field.md): particles of mass $m$ and speed $u$, a fixed centre of strength $\kappa \neq 0$, $b = 2|\kappa| / (m u^2)$, and the deflection $\varphi \in (0, \pi)$ of a particle with impact parameter $p > 0$, $p = \tfrac{b}{2}\cot(\varphi/2)$. A beam with uniform areal density of impact points crosses the centre.

1. The cross section for deflection into the cone $\varphi > \varphi_0$ is $\sigma(\varphi_0) = \pi p(\varphi_0)^2 = \dfrac{\pi b^2}{4} \cot^2 \dfrac{\varphi_0}{2}$ for $0 < \varphi_0 < \pi$; it tends to $+\infty$ as $\varphi_0 \to 0$.
2. The differential cross section, the rate into solid angle about the direction at angle $\varphi$ per unit incident flux, is

    $$\frac{d\sigma}{d\Omega} = \frac{p}{\sin\varphi}\left|\frac{dp}{d\varphi}\right| = \left(\frac{b}{4}\right)^2 \csc^4\frac{\varphi}{2}, \qquad 0 < \varphi < \pi .$$

3. Let a foil of thickness $t$ contain $n$ such centres per unit volume, scattering independently, with $n t\, \sigma(\varphi_0) \ll 1$ so that a particle suffers at most one deflection larger than $\varphi_0$. To first order in $n t$, the fraction of the beam deflected beyond $\varphi \ge \varphi_0$ is $\tfrac{\pi}{4} n t\, b^2 \cot^2(\varphi/2)$, and the number reaching unit area of a screen at distance $R$, in the direction $\varphi$, from $Q$ incident particles is

    $$y = \frac{Q\, n t\, b^2}{16 R^2} \csc^4 \frac{\varphi}{2} .$$

    So the count per unit area scales as $\csc^4(\varphi/2)$, as the thickness $t$, as $\kappa^2$, and as $(m u^2)^{-2}$.

Observations, not part of the model: Geiger and Marsden's counts of particles scattered by thin metal foils followed these four dependences over the ranges they could measure, which is the evidence Rutherford's single-scattering model was built to meet.

## Depends on

- [Deflection angle and closest approach in a repulsive Coulomb field](deflection-angle-and-closest-approach-in-a-repulsive-coulomb-field.md): the relation between $p$ and $\varphi$

## Proof depends on

- [Deflection angle and closest approach in a repulsive Coulomb field](deflection-angle-and-closest-approach-in-a-repulsive-coulomb-field.md): $p = \tfrac{b}{2}\cot(\varphi/2)$ is a decreasing bijection

## Expansion

Part 1: deflection beyond $\varphi_0$ happens exactly for $p < p(\varphi_0)$. Part 2: the annulus between $p$ and $p + dp$ maps onto the solid angle $2\pi \sin\varphi\, |d\varphi|$; with $dp/d\varphi = -\tfrac{b}{4}\csc^2(\varphi/2)$ and $\sin\varphi = 2\sin(\varphi/2)\cos(\varphi/2)$ the product is $(b/4)^2\csc^4(\varphi/2)$. Part 3: the probability of a deflection beyond $\varphi$ is $n t\, \sigma(\varphi)$ to first order, and the screen element at distance $R$ subtends $1/R^2$ of solid angle per unit area.

## Sources

- E. Rutherford, "The scattering of α and β particles by matter and the structure of the atom", *Philosophical Magazine*, Series 6, 21 (1911), 669–688, Section 3, "Probability of single deflexion through any angle", pp. 673–675, Eqs. (2)–(5). [doi:10.1080/14786440508637080](https://doi.org/10.1080/14786440508637080)
- H. Geiger and E. Marsden, "The laws of deflexion of α particles through large angles", *Philosophical Magazine*, Series 6, 25 (1913), 604–623 (data). [doi:10.1080/14786440408634197](https://doi.org/10.1080/14786440408634197)
