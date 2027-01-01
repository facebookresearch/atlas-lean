# Radiated energy and the remnant-mass bound in a binary black-hole merger

The energy a binary black-hole merger radiates is the drop in Bondi mass between early and late times, which is never negative. If horizon area does not decrease and the remnant is a Kerr black hole, the remnant mass is at least $\sqrt{(A_1 + A_2)/16\pi}$, so two nonspinning holes radiate at most $1 - 1/\sqrt2$ of their mass if their sum is the initial Bondi mass.

Work in units $G = c = 1$. Consider a vacuum spacetime that is asymptotically flat at future null infinity, with Bondi mass $M_B(u)$ on the cuts $u = \mathrm{const}$ of null infinity, and assume:

- (H1) *Bondi mass loss*: $\dfrac{dM_B}{du} = -\dfrac{1}{4\pi} \oint_{S^2} |N(u, \cdot)|^2\, d\Omega$, where $N$ is the Bondi news and the coefficient $1/(4\pi)$ specifies the normalization assumed here;
- (H2) *early and late states*: $M_B(u) \to M_i$ as $u \to -\infty$ and $M_B(u) \to M_f$ as $u \to +\infty$, where $M_f$ is the mass of a final Kerr black hole of dimensionless spin $\chi_f \in [0, 1]$, whose horizon area is $A_f = 8\pi M_f^2 \big(1 + \sqrt{1 - \chi_f^2}\big)$;
- (H3) *area increase*: the horizon area of the final hole is at least the sum $A_1 + A_2$ of the horizon areas of the two initial holes.

Then:

1. $M_B$ is non-increasing, and the radiated energy $E_{\mathrm{rad}} = M_i - M_f = \frac{1}{4\pi} \int_{-\infty}^{\infty} \oint |N|^2\, d\Omega\, du$ is non-negative.
2. $A_f \le 16\pi M_f^2$, so $M_f \ge \sqrt{(A_1 + A_2)/(16\pi)}$.
3. If the initial holes are nonspinning with masses $m_1, m_2 > 0$, so $A_j = 16\pi m_j^2$, then $M_f \ge \sqrt{m_1^2 + m_2^2}$, and when $M_i = m_1 + m_2$,

    $$
    \frac{E_{\mathrm{rad}}}{m_1 + m_2} \le 1 - \frac{\sqrt{m_1^2 + m_2^2}}{m_1 + m_2} \le 1 - \frac{1}{\sqrt2} \approx 0.293 ,
    $$

    with equality in the last step exactly when $m_1 = m_2$.

4. If the initial holes are Kerr holes of masses $m_j$ and spins $\chi_j \in [0, 1]$, then $A_j \ge 8\pi m_j^2$, so $M_f \ge \sqrt{(m_1^2 + m_2^2)/2}$ and, when $M_i = m_1 + m_2$, $E_{\mathrm{rad}}/(m_1 + m_2) \le 1/2$.

The bounds are far from attained in practice: numerical evolutions of quasi-circular binaries radiate a few per cent of the mass. The identification $M_i = m_1 + m_2$ neglects the binding energy of the initial orbit, which is $O(m_1 m_2 / d)$ at separation $d$.

## Depends on


- [Kerr metric in Boyer–Lindquist coordinates](../rotating-black-holes/kerr-metric-boyer-lindquist.md): the final Kerr black hole of hypothesis (H2) and its spin
- [Horizons and extremality of the Kerr metric](../rotating-black-holes/kerr-horizons-and-extremality.md): the outer horizon $r_+$ and the range $|a| \le M$, which give $\chi_f \in [0, 1]$ and the horizon whose area enters (H2) and (H3)
- [Christodoulou irreducible mass of a Kerr black hole](../rotating-black-holes/kerr-irreducible-mass.md): the Kerr horizon area $A = 8\pi M r_+ = 8\pi M^2(1 + \sqrt{1 - \chi^2})$ quoted in (H2)
- [Bondi news in Bondi gauge](bondi-gauge-news.md)

## Proof depends on

- [Christodoulou irreducible mass of a Kerr black hole](../rotating-black-holes/kerr-irreducible-mass.md): the area formula for the initial Kerr holes in part 4

## Expansion

The radial-coefficient and news definitions give the first-order Bondi–Sachs notation and fix the normalization of $N$. The remaining asymptotic steps are to develop the vacuum expansion through the order that determines the mass aspect, define the Bondi mass on a cut, and derive (H1) with flux coefficient $1/(4\pi)$ in this news convention. For (H3), state and prove Hawking’s event-horizon area theorem with the null energy condition, regular future null infinity, and the global predictability hypotheses needed for the area comparison.

Given (H1)–(H3), part 1 integrates (H1) and uses the finite early and late mass limits. Part 2 combines the area comparison with $\sqrt{1-\chi_f^2}\le1$. Part 3 uses the nonspinning area formula and $\sqrt{m_1^2+m_2^2}\ge(m_1+m_2)/\sqrt2$, with equality exactly at equal masses. Part 4 uses $1+\sqrt{1-\chi_j^2}\ge1$ and the same mean inequality. The existing Kerr irreducible-mass page supplies the area formula in (H2) and for the initial Kerr holes in part 4; it does not establish (H1) or (H3).

The [numerical-relativity coalescence problem](numerical-relativity-coalescence-problem.md) concerns computing $E_{\mathrm{rad}}$ and $M_f$ from specified initial data. For nonspinning initial holes, a nonspinning remnant and additive initial mass $M_i=m_1+m_2$, the area bound reduces to the merger bound in the Bekenstein–Hawking entropy and first-law page.

## Sources

- H. Bondi, M. G. J. van der Burg and A. W. K. Metzner, "Gravitational waves in general relativity, VII. Waves from axi-symmetric isolated systems", *Proceedings of the Royal Society of London A* 269 (1962), 21–52. [doi:10.1098/rspa.1962.0161](https://doi.org/10.1098/rspa.1962.0161)
- R. K. Sachs, "Gravitational waves in general relativity VIII. Waves in asymptotically flat space-time", *Proceedings of the Royal Society of London A* 270 (1962), 103–126. [doi:10.1098/rspa.1962.0206](https://doi.org/10.1098/rspa.1962.0206)
- S. W. Hawking, "Gravitational Radiation from Colliding Black Holes", *Physical Review Letters* 26 (1971), 1344–1346. [doi:10.1103/PhysRevLett.26.1344](https://doi.org/10.1103/PhysRevLett.26.1344)
- D. Christodoulou, "Reversible and Irreversible Transformations in Black-Hole Physics", *Physical Review Letters* 25 (1970), 1596–1597. [doi:10.1103/PhysRevLett.25.1596](https://doi.org/10.1103/PhysRevLett.25.1596)
- R. P. Kerr, "Gravitational Field of a Spinning Mass as an Example of Algebraically Special Metrics", *Physical Review Letters* 11 (1963), 237–238. [doi:10.1103/PhysRevLett.11.237](https://doi.org/10.1103/PhysRevLett.11.237)
- N. T. Bishop and L. Rezzolla, "Extraction of gravitational waves in numerical relativity", *Living Reviews in Relativity* 19 (2016), 2; [arXiv:1606.02532v2](https://arxiv.org/abs/1606.02532v2), Eq. (117) (energy flux $\frac{1}{16\pi}\oint |\int r\psi_4\, dt'|^2 d\Omega$), and Eqs. (271)–(276) (news $N = \tfrac12 \partial_u H$ and $\psi_4^0 = 2\partial_u \bar N = \partial_u^2 \bar H$), which together give the flux $\frac{1}{4\pi}\oint |N|^2 d\Omega$ in this normalization. [doi:10.1007/s41114-016-0001-9](https://doi.org/10.1007/s41114-016-0001-9)
