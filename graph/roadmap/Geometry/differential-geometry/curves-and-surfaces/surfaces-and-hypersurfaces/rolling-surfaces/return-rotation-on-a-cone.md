# Return rotation on a cone

Fix $0<\alpha<\pi/2$ and $r>0$. On the punctured cone $z=-\sqrt{x^2+y^2}\cot\alpha$ with $z<0$, take the circle

$$c(t)=(r\cos(2\pi t),r\sin(2\pi t),-r\cot\alpha),\quad 0\le t\le1.$$

Parallel transport around $c$ rotates the tangent plane at $c(0)$ by $2\pi(1-\sin\alpha)$ modulo $2\pi$, using the orientation of the developed sector.

## Depends on

- [Tangent plane of a smooth embedded surface](../tangent-plane-of-an-embedded-surface.md)
- [Parallel transport along a smooth surface curve](../turning-and-parallel-transport/parallel-transport.md)
- [Orienting a smooth surface in three-space](../orientation-of-an-embedded-surface.md)
- [Developing a cut circular cone](developing-a-cut-circular-cone.md)

## Proof depends on

- [First fundamental form of an embedded surface](../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/first-fundamental-form-of-a-surface.md)
- [Transport under a Riemannian isometry](transport-under-a-riemannian-isometry.md)

## Expansion

Use generator distance $s=\sqrt{x^2+y^2}/\sin\alpha$ and longitude $\phi$. Check the metric $ds^2+s^2\sin^2\alpha\,d\phi^2$ and compare the sector orientation with increasing $s$ followed by increasing $\phi$. Track a constant vector against the radial frame, justify the limits at the two edges and recover the signed representative $-2\pi\sin\alpha$.

## Sources

- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), M2 AAG, 2026–27, PDF dated 10 December 2026, pp. 258–260, Lemma 3.13 and its application to the circle on p. 259, Figure 19.
