# Penrose transform for massless free fields

**Theorem (Penrose).** For each half-integer $h$, holomorphic massless free fields of helicity $h$ on complexified Minkowski space correspond bijectively to the sheaf cohomology group $H^1(\mathbb{PT} \setminus I, \mathcal{O}(-2h-2))$, by contour integrals over the twistor lines.

Notation is that of [twistor space and the incidence relation](twistor-space-and-incidence.md). The lines $L_x$ of the [Klein correspondence](klein-correspondence.md) are the lines of $\mathbb{PT}$ not meeting $I$; $\mathcal{O}(k)$ is the sheaf of holomorphic functions of homogeneity degree $k$ in $Z$. On an open set $U \subset \mathbb{CM}$, a massless free field of helicity $h$ is:

- for $h > 0$, a holomorphic symmetric spinor field $\varphi_{A'B' \dots C'}$ with $2h$ indices and $\nabla^{AA'} \varphi_{A'B' \dots C'} = 0$;
- for $h < 0$, a holomorphic symmetric spinor field $\varphi_{AB \dots C}$ with $2|h|$ indices and $\nabla^{AA'} \varphi_{AB \dots C} = 0$;
- for $h = 0$, a holomorphic function $\varphi$ with $\square \varphi = 0$.

Precise form. For each half-integer $h$ there is an isomorphism from $H^1(\mathbb{PT} \setminus I, \mathcal{O}(-2h-2))$ onto the helicity-$h$ fields on $U = \mathbb{CM}$ (for $h < 0$ the representatives have degree $2|h| - 2$). For $h > 0$ and a Čech representative $f$ on a two-set cover, it is given by the contour integral

$$
\varphi_{A' \dots C'}(x) = \frac{1}{2 \pi i} \oint \pi_{A'} \cdots \pi_{C'}\, f(i x \pi, \pi)\, \pi_{E'}\, d\pi^{E'},
$$

taken over a contour in $L_x$ separating the singularities of $f$; for $h \le 0$ the integrand is $f$ itself ($h = 0$) or its $2|h|$-fold derivative in $\omega$ ($h < 0$).

## Depends on

- [Twistor space and the incidence relation](twistor-space-and-incidence.md)
- [Klein correspondence for complexified Minkowski space](klein-correspondence.md)
- [First Čech cohomology on a two-set cover](first-cech-cohomology-on-a-two-set-cover.md)

## Proof depends on

- [Klein correspondence for complexified Minkowski space](klein-correspondence.md)
- [Laurent normal form for cohomology on a twistor line](laurent-normal-form-on-a-twistor-line.md)
- [Serre duality by contour integration on a twistor line](serre-duality-by-contour-on-a-twistor-line.md)

## Expansion

The [two-set Čech quotient](first-cech-cohomology-on-a-two-set-cover.md) describes representatives modulo coboundaries, and the [Leray criterion](leray-criterion-for-a-two-set-cover.md) explains when one cover computes sheaf cohomology. On a twistor line, the [Laurent normal form](laurent-normal-form-on-a-twistor-line.md) computes $H^1$, and the [contour pairing](serre-duality-by-contour-on-a-twistor-line.md) explains the linewise integral for nonnegative helicity. To prove the full isomorphism, the remaining steps are to develop the correspondence-space double fibration and its relative de Rham resolution, then identify the direct-image operators with the massless field equations and prove that the resulting transform is bijective, including the differentiated formula for negative helicity. The forward-tube question is separate: Atiyah, Dunajski and Mason (§2.3) discuss extension to a future tube but write the cohomology group on $\mathbb{PT}\setminus I$. No transform on $\mathbb{PT}^{+}$ or positive-frequency boundary-value theorem is asserted here.

## Sources

- M. G. Eastwood, R. Penrose and R. O. Wells, Jr., "Cohomology and massless fields", Communications in Mathematical Physics 78 (1981), 305–351. https://doi.org/10.1007/BF01942327
- R. S. Ward and R. O. Wells, Jr., *Twistor Geometry and Field Theory*, Cambridge University Press, 1990. https://doi.org/10.1017/CBO9780511524493
- S. A. Huggett and K. P. Tod, *An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994. https://doi.org/10.1017/CBO9780511624018
- M. Wolf, "A first course on twistors, integrability and gluon scattering amplitudes", Journal of Physics A 43 (2010), 393001; arXiv:1001.3871v2, Section 2, eqs. (2.1)–(2.6) and Theorem 2.2 (the statement). Wolf uses the incidence $z^\alpha = x^{\alpha\dot\beta}\lambda_{\dot\beta}$, eq. (1.16); this page translates his formulas to the incidence $\omega = i x \pi$ by $\omega=i z$, $\pi=\lambda$. In these coordinates a representative becomes $f(\omega,\pi)=f_{\mathrm{Wolf}}(-i\omega,\pi)$. https://doi.org/10.1088/1751-8113/43/39/393001
- M. Atiyah, M. Dunajski and L. J. Mason, "Twistor theory at fifty: from contour integrals to twistor strings", Proceedings of the Royal Society A 473 (2017), 20170530; arXiv:1704.07464v2, Section 2.3 (the contour integral as a cohomology class on $L_x$, and the forward-tube remark in the Expansion). https://doi.org/10.1098/rspa.2017.0530
