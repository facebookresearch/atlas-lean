# Unilateral half-space problem for two spheres

For two spheres in the small-contact model, let $R$ and $E^*$ be their reduced radius and modulus. Prescribe a compressive normal force $F>0$ along the line of centres. The unknowns are a nonnegative measurable axisymmetric pressure $p$ on the tangent plane and an approach $\delta$ of distant points of the bodies, positive for closing motion. Write $r=|x|$ for $x\in\mathbb R^2$ and use $p(r)$ for the radial profile.

The **frictionless nonadhesive contact problem** requires zero tangential traction, finite Boussinesq displacement $w_p$ and the following gap, contact conditions and load balance:

$$
\begin{aligned}
g(x)&=\frac{|x|^2}{2R}+w_p(x)-\delta,\\
g(x)&\ge 0,\qquad p(|x|)\ge 0,\qquad p(|x|)g(x)=0,\\
\int_{\mathbb R^2}p(|x|)\,d^2x&=F.
\end{aligned}
$$

The contact set is where the gap vanishes. Its boundary may have zero pressure.

## Depends on

- [Reduced radius and modulus for two spheres](reduced-radius-and-modulus-for-two-spheres.md)
- [Boussinesq normal surface displacement](boussinesq-normal-surface-displacement.md)
- [Is Admissible Contact](../contact-and-tribology/contact-and-lubrication/is-admissible-contact.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Sources

- V. L. Popov, M. Heß and E. Willert, [*Handbook of Contact Mechanics*](https://depositonce.tu-berlin.de/bitstreams/f8b48423-a130-4e72-b9e7-bd89b8d10233/download#page=19), Springer (2019), §2.2, p. 6, (2.3)–(2.4), for the displacement and mixed boundary conditions; §2.5.3, (2.28), p. 15, for the profile and (2.30), p. 16, for the Hertz pressure, which vanishes at the rim.
- M. Gonzalez and A. M. Cuitiño, [*A nonlocal contact formulation for confined granular systems*](https://web.ics.purdue.edu/~gonza226/papers/GonzalezCuitino2011.pdf#page=4), *J. Mech. Phys. Solids* 60 (2012), §2.2, pp. 336–337, (4), Fig. 3 and the local case after (9), for the relative approach and compatibility.
- Q. J. Wang et al., [*FFT-Based Methods for Computational Contact Mechanics*](https://www.frontiersin.org/journals/mechanical-engineering/articles/10.3389/fmech.2020.00061/pdf#page=22), *Front. Mech. Eng.* 6 (2020), Appendix, p. 22, (A1) for the strict alternatives between gap and compression away from the rim, and (A3) for the total load. The weak conditions here relax (A1) at the Hertz rim: both $g$ and $p$ vanish there, and the rim belongs to the contact set.
