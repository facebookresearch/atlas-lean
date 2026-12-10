# Vanishing current of a filled band and semiclassical hole equivalence

Because the gradient of a smooth reciprocal-lattice-periodic band integrates to zero over the first Brillouin zone, a completely filled band carries zero semiclassical current and an unoccupied state behaves dynamically as a positive-charge hole with opposite effective mass.

**Theorem.** Let $\Lambda \subset \mathbb{R}^d$ ($d \ge 1$) be a Bravais lattice with reciprocal lattice $\Lambda^*$ and fundamental domain (first Brillouin zone) $\mathrm{BZ}$, let $\hbar > 0$, $q \ne 0$, and let $E_n \in C^2(\mathbb{R}^d;\mathbb{R})$ be $\Lambda^*$-periodic.

**1. Zero current of a filled band.** The integral of the band group velocity over the first Brillouin zone vanishes identically:

$$
\mathbf{J}_{\mathrm{full}} = q \int_{\mathrm{BZ}} \mathbf{v}_n(\mathbf{k})\,\frac{d^d k}{(2\pi)^d} = \frac{q}{\hbar} \int_{\mathrm{BZ}} \nabla_{\mathbf{k}} E_n(\mathbf{k})\,\frac{d^d k}{(2\pi)^d} = \mathbf{0}.
$$

**2. Hole current equivalence.** For any measurable subset $U \subseteq \mathrm{BZ}$ of unoccupied states (with complement $O = \mathrm{BZ} \setminus U$ occupied), the net current carried by the occupied states equals the current of carriers of opposite charge $-q$ occupying $U$:

$$
\mathbf{J}(O) = q\int_O \mathbf{v}_n(\mathbf{k})\,\frac{d^d k}{(2\pi)^d} = (-q)\int_U \mathbf{v}_n(\mathbf{k})\,\frac{d^d k}{(2\pi)^d}.
$$

**3. Hole dynamics.** Assume time-reversal symmetry $E_n(-\mathbf{k}) = E_n(\mathbf{k})$ and define hole wavevector $\mathbf{k}_h = -\mathbf{k}$ and hole energy $E_h(\mathbf{k}_h) = -E_n(-\mathbf{k}_h)$. Then an unoccupied state evolving under the semiclassical Lorentz equation obeys the hole equations with charge $-q$ and opposite inverse effective mass:

$$
\mathbf{v}_h(\mathbf{k}_h) = \frac{1}{\hbar}\nabla_{\mathbf{k}_h} E_h(\mathbf{k}_h) = \mathbf{v}_n(\mathbf{k}), \qquad \hbar\dot{\mathbf{k}}_h = (-q)\big(\mathbf{E} + \mathbf{v}_h\times\mathbf{B}\big), \qquad M_h^{-1}(\mathbf{k}_h) = -M_n^{-1}(\mathbf{k}).
$$

## Context

Explains why completely filled bands are electrical insulators and why a nearly filled valence band with negative electron effective mass near its top conducts like positively charged holes with positive hole effective mass.

## Depends on

- [Semiclassical equations of motion and effective-mass tensor of a Bloch electron](semiclassical-band-equations-of-motion.md)
- [The first Brillouin zone is a fundamental domain](../../../../Geometry/discrete-geometry/part-02/reciprocal-lattices-and-brillouin-zones/is-add-fundamental-domain-first-brilloui.md)

## Proof depends on

- [Semiclassical equations of motion and effective-mass tensor of a Bloch electron](semiclassical-band-equations-of-motion.md)
- [The first Brillouin zone is a fundamental domain](../../../../Geometry/discrete-geometry/part-02/reciprocal-lattices-and-brillouin-zones/is-add-fundamental-domain-first-brilloui.md)

## Expansion

Change variables to primitive reciprocal-lattice coordinates $\mathbf{k} = \sum_{j=1}^d s_j \mathbf{b}_j$ with $s \in [0, 1)^d$ (a fundamental domain having the same integral as $\mathrm{BZ}$ by periodicity). Each partial derivative $\partial_{s_j} E_n$ integrates to $E_n|_{s_j=1} - E_n|_{s_j=0} = 0$, proving part 1. Part 2 follows by writing $\int_O = \int_{\mathrm{BZ}} - \int_U = -\int_U$. Part 3 differentiates $E_h(\mathbf{k}_h) = -E_n(\mathbf{k}_h)$ directly using $E_n(-\mathbf{k}) = E_n(\mathbf{k})$.

## Sources

- W. Heisenberg, "Zum Paulischen Ausschließungsprinzip", *Annalen der Physik* 402, 888–904 (1931), [doi.org](https://doi.org/10.1002/andp.19314020710).
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 12, pp. 221–229.
- C. Kittel, *Introduction to Solid State Physics*, 8th ed. (Wiley, 2005), Chapter 8, pp. 194–199.
