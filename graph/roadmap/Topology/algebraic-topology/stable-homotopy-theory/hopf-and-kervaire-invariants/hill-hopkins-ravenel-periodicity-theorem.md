# Hill–Hopkins–Ravenel Periodicity Theorem

Let $G=C_8$. Work at $2$ and put $R_H=N_{C_2}^H MU_{\mathbb R}$ for each nontrivial subgroup $H\le G$, using the norm of Real bordism. Write $\rho_H$ for the real regular representation. For $i\ge 1$ take the classes

$$
\bar r_i^H\in\pi_{i\rho_{C_2}}^{C_2}R_H
$$

of Hill, Hopkins and Ravenel (5.46): these are the coefficients of $x^{i+1}$ in the strict isomorphism from the Real formal group law to the $2$-typification of its translate by a generator of $H$. Use the canonical map from $R_H$ to the restriction of $R_G$ to $H$ and set $\bar d_k^H=N_{C_2}^H(\bar r_{2^k-1}^H)$ for $k\ge 1$, now using the norm on homotopy classes. Invert the product

$$
D=N_{C_2}^G(\bar d_4^{C_2})\,N_{C_4}^G(\bar d_2^{C_4})\,\bar d_1^G
\in\pi_{19\rho_G}^G R_G.
$$

Let $E=D^{-1}R_G$. Write $E^G$ for its derived categorical fixed points and $\Omega=E^{hG}$ for its homotopy fixed points. The latter are the derived fixed points of the function spectrum $F(EG_+,E)$, where $EG$ is a contractible free $G$-CW complex and $+$ adds a disjoint basepoint.

The cohomology theory represented by $\Omega$ satisfies $\Omega^q(X)\cong\Omega^{q+256}(X)$ for all spaces $X$ and all integers $q$. More precisely, there is a periodicity class $v\in\pi_{256}^G E$ whose multiplication induces both isomorphisms below for each $m\in\mathbb Z$:

$$
\pi_m(E^G)\xrightarrow{\ \cdot v\ }\pi_{m+256}(E^G),
\qquad
\pi_m\Omega\xrightarrow{\ \cdot v\ }\pi_{m+256}\Omega.
$$

The class $v$ is represented in the slice spectral sequence by $(\Delta^G)^{16}$, where $\Delta^G=u_{2\rho_G}(\bar d_1^G)^2$. Here $u_{2\rho_G}$ is the orientation class for the doubled regular representation in equivariant ordinary homology with constant $\mathbb Z_{(2)}$ coefficients, mapped into the zero slice.

## Expansion

- Construct the Real orientation and the generators for the three subgroups. Check the norm and divisibility hypotheses on $D$ in Theorem 9.16.
- Build the slice spectral sequence graded by virtual real representations. Isolate the slice differentials and the subgroup permanent cycles of Corollary 9.13, then the norm calculation and the restriction of the degree-$256$ class to a nonequivariant unit.
- Establish the induced equivalence on homotopy fixed points and its action on the represented theory. Use the Homotopy Fixed Point Theorem to compare the two periodicity maps.

## Depends on

- [Hill–Hopkins–Ravenel Gap Theorem](hill-hopkins-ravenel-gap-theorem.md), for the norm, localization and equivariant grading only.
- [Strict isomorphisms of formal group laws](../../complex-oriented-cohomology/formal-group-isomorphisms.md)
- [p-typical formal group laws](../../complex-oriented-cohomology/p-typical-formal-groups.md)
- [The reduced cohomology theory of a spectrum](../spectrum-cohomology.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)
- [Spectral sequence pages and indexing](../../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md)

## Proof depends on

- [Ring spectra](../ring-spectra.md)
- [The smash product of spectra](../smash-product-of-spectra.md)

## Sources

- M. A. Hill, M. J. Hopkins, and D. C. Ravenel, [*On the nonexistence of elements of Kervaire invariant one*](https://annals.math.princeton.edu/wp-content/uploads/annals-v184-n1-p01-p.pdf), *Annals of Mathematics* **184** (2016), 1–262, Theorem 1.7 and §1.2 (pp. 3–5); pp. 27, 48–49 (Definition 3.12), §5.1 (5.1), §5.4.2 (5.46)–(5.47) and p. 116 for the classes and norms; Theorem 9.9, Corollary 9.13, §9.2 (especially pp. 114, 116–117, Theorem 9.16, Corollary 9.17, Theorem 9.19 and Corollary 9.21), and §10, Definition 10.1, (10.2), Theorem 10.8 and Corollary 10.9 (pp. 118–120).
