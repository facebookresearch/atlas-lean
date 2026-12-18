# General Kutta–Joukowski circulation lift theorem

In steady two-dimensional inviscid incompressible irrotational flow with uniform free stream $U_\infty e^{i\alpha}$ and counterclockwise circulation $\Gamma$ around any smooth closed body, the drag vanishes and the transverse lift per unit span equals $L = -\rho U_\infty \Gamma$.

**Theorem (Kutta–Joukowski).** In the setting of the Blasius contour-integral theorem for a compact body $K \subset \mathbb{C}$ in steady two-dimensional inviscid incompressible irrotational flow of constant density $\rho > 0$, suppose the holomorphic exterior complex velocity $W(z) = u - iv$ approaches a uniform free stream of speed $U_\infty > 0$ at angle of attack $\alpha \in \mathbb{R}$ as $|z| \to \infty$, admitting the Laurent expansion

$$
W(z) = U_\infty e^{-i\alpha} + \frac{\Gamma}{2\pi i z} + O\!\left(|z|^{-2}\right) \qquad (|z| \to \infty),
$$

where $\Gamma = \operatorname{Re}\oint_C W(z)\,dz \in \mathbb{R}$ is the **counterclockwise circulation** around $K$ (with no net source or sink inside $K$, so $\operatorname{Im}\oint_C W(z)\,dz = 0$). Then the complex force exerted on $K$ is

$$
F_x - i F_y = i\rho U_\infty e^{-i\alpha} \Gamma,
$$

equivalently, decomposing $(F_x, F_y)$ into drag $D$ parallel to the free stream $(\cos\alpha, \sin\alpha)$ and lift $L$ perpendicular (rotated $+\pi/2$ counterclockwise from the free stream, $(-\sin\alpha, \cos\alpha)$):

$$
D = 0, \qquad L = -\rho U_\infty \Gamma = \rho U_\infty \Gamma_{\mathrm{cw}},
$$

where $\Gamma_{\mathrm{cw}} = -\Gamma$ is the clockwise circulation. In particular, zero circulation gives zero force (d'Alembert's paradox in two dimensions), while positive clockwise bound circulation produces upward lift perpendicular to the oncoming stream regardless of the body's cross-sectional shape.

## Context

General circulation-lift theorem for arbitrary smooth two-dimensional bodies; complements the Joukowski-airfoil specialization and thin-airfoil camber formula by showing that lift depends solely on $\rho$, $U_\infty$, and the bound circulation $\Gamma$.

## Depends on

- [Blasius contour-integral force and pitching-moment theorem](blasius-contour-force-and-moment-theorem.md)
- [D'Alembert's paradox for a sphere](../../rotational-fluid-motion/d-alembert-s-paradox-for-a-sphere.md)

## Proof depends on

- [Blasius contour-integral force and pitching-moment theorem](blasius-contour-force-and-moment-theorem.md)

## Expansion

Squaring the far-field Laurent expansion of $W(z)$ gives

$$
W(z)^2 = U_\infty^2 e^{-2i\alpha} + \frac{U_\infty e^{-i\alpha}\Gamma}{\pi i z} + O(|z|^{-2}).
$$

Deforming the Blasius contour $C$ to a large circle $|z| = R$ enclosing $K$ and applying Cauchy's residue theorem gives $\oint_C W(z)^2\,dz = 2 U_\infty e^{-i\alpha}\Gamma$. Multiplying by $\frac{i\rho}{2}$ gives $F_x - i F_y = i\rho U_\infty e^{-i\alpha}\Gamma$, hence $F_x + i F_y = -i\rho U_\infty e^{i\alpha}\Gamma$, which has zero component along $e^{i\alpha}$ and component $-\rho U_\infty\Gamma$ along $i e^{i\alpha}$.

## Sources

- W. M. Kutta, "Auftriebskräfte in strömenden Flüssigkeiten", *Illustrierte Aeronautische Mitteilungen* 6, 133–135 (1902).
- N. E. Joukowski, "De la chute dans l'air de corps légers de forme allongée, animés d'un mouvement rotatoire", *Bulletin de l'Institut Aérodynamique de Koutchino* 1, 51–65 (1906).
- G. K. Batchelor, *An Introduction to Fluid Dynamics* (Cambridge University Press, 1967), Chapter 6, pp. 406–409, [Cambridge Core](https://doi.org/10.1017/CBO9780511800955).
