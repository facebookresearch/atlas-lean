# Deflection angle and closest approach in a repulsive Coulomb field

A point charge approaching a fixed like charge with speed $u$ and impact parameter $p$ moves on a hyperbola and is deflected by the angle $\varphi$ with $\cot(\varphi/2) = 2p/b$, where $b$ is the closest distance of a head-on approach; its closest distance is $\tfrac{b}{2}\big(1 + \csc(\varphi/2)\big)$.

Let $m > 0$, $u > 0$, $p > 0$ and $\kappa > 0$. A particle of mass $m$ moves in $\mathbb{R}^3 \setminus \{0\}$ under the repulsive central force $F(x) = \kappa\, x / |x|^3$ of a fixed point charge at the origin (potential energy $\kappa / |x|$; $\kappa = q_1 q_2 / (4\pi\varepsilon_0)$ in SI units). As $t \to -\infty$ its velocity tends to $u\, e$ for a unit vector $e$ and its path is asymptotic to a line at distance $p$ from the origin. Let

$$b = \frac{2\kappa}{m u^2},$$

the distance at which a particle aimed at the origin stops.

1. The orbit is the branch of a hyperbola with the origin at its outer focus; as $t \to +\infty$ the velocity tends to $u\, e'$ with $e' \cdot e = \cos\varphi$ for a unique $\varphi \in (0, \pi)$, and

    $$\cot\frac{\varphi}{2} = \frac{2p}{b} .$$

    The outgoing direction is turned through $\varphi$ away from the centre in the plane of the orbit: $e' = \cos\varphi\, e + \sin\varphi\, d/p$, where $d$ is the point of the incoming asymptote nearest the origin (Rutherford, Section 2, pp. 672–673: the hyperbola with the centre as external focus, incoming and outgoing directions making equal angles with the apse line (fig. 1), and the deviation of Eq. (1)).

2. The least distance from the origin is $r_{\min} = \dfrac{b}{2} + \sqrt{\dfrac{b^2}{4} + p^2} = \dfrac{b}{2}\left(1 + \csc\dfrac{\varphi}{2}\right)$, and the speed there is $u p / r_{\min} = u\sqrt{1 - b / r_{\min}}$.
3. The map $p \mapsto \varphi$ is a decreasing bijection from $(0, \infty)$ onto $(0, \pi)$: $\varphi \to \pi$ as $p \to 0$ and $\varphi \to 0$ as $p \to \infty$.
4. For attraction ($\kappa<0$) at the same incoming speed and impact parameter, the unsigned deflection still satisfies $\cot(\varphi/2)=2p/b$ with $b=2|\kappa|/(mu^2)$. The centre of attraction is at the **inner** focus of the occupied hyperbolic branch; the particle turns toward the centre rather than away from it, and $e' = \cos\varphi\, e - \sin\varphi\, d/p$; the deflection angle is Rutherford's (Section 2, p. 673, footnote to Eq. (1): "the deflexion is unaltered if the forces are attractive instead of repulsive"). Here $b$ is a length scale, not a head-on stopping distance.

The scattering centre is fixed, as for a target much heavier than the particle. For a target of finite mass $M$ the same relations hold in the centre-of-mass frame with $m$ replaced by $mM/(m + M)$, $u$ the relative speed and $\varphi$ the centre-of-mass angle.

## Expansion

Energy and angular momentum give $\tfrac12 m v^2 + \kappa / r = \tfrac12 m u^2$ and $|x \times \dot{x}| = u p$. The conserved eccentricity vector has magnitude $\varepsilon = \sqrt{1 + (2p/b)^2} > 1$, and the asymptotes make the angle $\pi - \varphi$ with $\cos\big((\pi - \varphi)/2\big) = 1/\varepsilon$, which gives part 1. At the apse $\dot{r} = 0$, so $r_{\min}^2 - b\, r_{\min} - p^2 = 0$, which gives part 2. Subgoals: conservation of the eccentricity vector for an inverse-square force of either sign, and the polar equation of the orbit with $\varepsilon > 1$.

Proof prerequisites:

- [Eccentricity vector of a state](../../classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/eccentricity-vector.md): with $\mu = -\kappa / m$, its conservation gives the orbit and the asymptotic directions

## Sources

- E. Rutherford, "The scattering of α and β particles by matter and the structure of the atom", *Philosophical Magazine*, Series 6, 21 (1911), 669–688, Section 2, pp. 671–673, Eq. (1) and the footnote on attractive forces. [doi:10.1080/14786440508637080](https://doi.org/10.1080/14786440508637080)
