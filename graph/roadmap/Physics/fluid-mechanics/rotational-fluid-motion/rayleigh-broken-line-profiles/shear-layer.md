# Instability of Rayleigh's broken-line shear layer

Let $b,V>0$. In the whole $xy$-plane, consider an inviscid incompressible fluid of constant density flowing with velocity $(U(y),0)$, where

$$U(y)=\begin{cases}-V & y\le -b/2,\\ 2Vy/b & |y|<b/2,\\ V & y\ge b/2.\end{cases}$$

Consider two-dimensional linear disturbances that displace the two corners of the profile without changing the vorticity within each layer. A normal mode has the factor $e^{i(kx+nt)}$, with time $t$, real wavenumber $k>0$ and $n\in\mathbb C$. Growth means $\operatorname{Im}n<0$ in this convention.

The transverse velocity amplitude $v$ decays as $y\to\pm\infty$ and has the form $Ae^{ky}+Be^{-ky}$ with separate complex coefficients in each open layer. At each corner $y=a$, match the normal displacement and pressure: for a common displacement amplitude $H_a$ on both sides,

$$v(a^-)=v(a^+)=i(n+kU(a))H_a,\qquad \big[(U+n/k)v'-U'v\big]_a=0,$$

where primes denote $y$ derivatives and brackets denote the upper trace minus the lower trace. In Rayleigh's displacement formulation, put $q=kb$ and write $H_+,H_-$ for the complex amplitudes at $b/2,-b/2$, respectively. The mode equations require a nonzero pair satisfying

$$\begin{aligned}
(q-1+nb/V)H_+ + e^{-q}H_- &= 0,\\
e^{-q}H_+ + (q-1-nb/V)H_- &= 0.
\end{aligned}$$

A mode exists for a given $n$ if and only if

$$n^2=\frac{V^2}{b^2}\big[(kb-1)^2-e^{-2kb}\big].$$

Let $k_*>0$ be the critical wavenumber, defined by taking $k_*b$ to be the positive zero of $(q-1)^2-e^{-2q}$. A growing mode exists exactly for $0<kb<k_*b$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Rayleigh estimates the peak growth at $kb\approx0.8$ and the cutoff at $kb\approx1.3$ (p. 480, table after (30) and following paragraph). Chua gives about $0.4$ and $0.64$, respectively, using $\alpha=kb/2$ (pp. 26–27). For the same cutoff, Meng and Guo report $k_*b/2\approx0.6392$, or $k_*b\approx1.278$ in full widths (pp. 3–4, Fig. 1(a) and (24); p. 7, Fig. 5(b)). The version consulted for this finer numerical estimate is a preprint.

## Sources

- Lord Rayleigh, [*On the stability, or instability, of certain fluid motions*](https://archive.org/details/cu31924073426870/page/474/mode/2up), Proc. London Math. Soc. **11** (1880), 57–70, reprinted in *Scientific Papers*, vol. 1 (Cambridge, 1899), art. 66, pp. 475, 477–480, (2)–(3), (15)–(30) and table; pp. 485–486, (51)–(55) and the restriction on vorticity.
- Horace Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb/page/670/mode/2up), 6th ed. (1932, Dover printing 1945), §367, pp. 670–672, (1)–(15), especially pressure matching after (9) and the dispersion relation (14). Here $2h=b$, $\mathrm{u}=V$ and $\sigma=n$ in Lamb's notation.
- Dexter Chua, [*Part III — Hydrodynamic Stability*](https://dec41.user.srcf.net/notes/III_M/hydrodynamic_stability.pdf), Michaelmas 2017 notes for C. P. Caulfield's course, “Piecewise-linear profiles”, pp. 25–27, matching conditions, constant-density example and dispersion plot. The dimensional phase speed is $-n/k$ here.
- C. Meng and Z. Guo, [*Vorticity wave interaction and exceptional points in shear flow instabilities*](https://arxiv.org/pdf/2303.11842v2), arXiv:2303.11842v2 (3 August 2023), §II, pp. 3–4, (24) and Fig. 2; p. 7, Fig. 5(b), with length scale $b/2$.
