# Hill–Hopkins–Ravenel Detection Theorem

Let $G=C_8$ and form the $2$-local norm $R_G=N_{C_2}^G MU_{\mathbb R}$ of Real bordism. Use the [class $D$ of the Periodicity Theorem](hill-hopkins-ravenel-periodicity-theorem.md), in degree $19$ times the real regular representation of $G$. Write $E=D^{-1}R_G$ and $\Omega=E^{hG}$ for its homotopy fixed points. Let $\eta\colon\mathbb S\to\Omega$ be the unit from the sphere spectrum.

For any integer $j>2$, put $n=2^{j+1}-2$. If $\theta\in\pi_n\mathbb S$ has Kervaire invariant one, then its image under the unit satisfies

$$
\eta_*(\theta)\ne 0\quad\text{in }\pi_n\Omega.
$$

## Expansion

- Construct the comparison maps from the $MU$-based Adams–Novikov spectral sequence to the classical mod-$2$ Adams spectral sequence and to the homotopy fixed point spectral sequence for $E$.
- Isolate algebraic detection: for $MU$-based classes of bidegree $(2,2^{j+1})$ mapping to $h_j^2$ on the classical $E_2$-page, establish nonvanishing in $H^2(G;\pi_{2^{j+1}}E)$, with coefficients taken on the underlying spectrum. Separate the Lubin–Tate calculation and the check that the coefficient map (11.7) sends $D$ to a unit.
- Track Adams filtration two through the comparisons and rule out an incoming differential hitting the detecting class in the homotopy fixed point spectral sequence.

## Depends on

- [Hill–Hopkins–Ravenel Periodicity Theorem](hill-hopkins-ravenel-periodicity-theorem.md), for the definitions of $D$, $E$ and $\Omega$ only.
- [Ring spectra](../ring-spectra.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)
- [Kervaire–Arf invariant of a framed manifold](kervaire-invariant-framed-manifold.md)

## Proof depends on

- [Browder theorem on the Kervaire invariant](browder-kervaire-invariant-criterion.md)
- [Classical mod-p Adams spectral sequence](../steenrod-algebra-and-adams-spectral-sequence/classical-adams-spectral-sequence.md)
- [Complex cobordism cooperations](../../complex-oriented-cohomology/mu-cooperations.md), for the $MU$-based Adams–Novikov term.
- [Second cohomology as a quotient of two-cocycles](../../../../GroupTheory/extensions-and-cohomology/group-cohomology-low-degree/second-cohomology.md)

## Sources

- M. A. Hill, M. J. Hopkins, and D. C. Ravenel, [*On the nonexistence of elements of Kervaire invariant one*](https://annals.math.princeton.edu/wp-content/uploads/annals-v184-n1-p01-p.pdf), *Annals of Mathematics* **184** (2016), 1–262, Theorem 1.6, §§1.2–1.3 (pp. 3–6), §5.1, Corollary 9.21, Theorems 11.1–11.2 and Propositions 11.3, 11.8 and 11.13 (§11.1, pp. 120–123), and §11.3.3 (pp. 128–129, (11.20)–(11.22)).
