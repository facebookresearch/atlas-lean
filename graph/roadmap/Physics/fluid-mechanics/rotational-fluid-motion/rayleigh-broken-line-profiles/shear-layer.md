# Instability of Rayleigh's broken-line shear layer

Let $b,V>0$. In the whole $xy$-plane, consider an inviscid incompressible fluid of constant density flowing with velocity $(U(y),0)$, where

$$U(y)=\begin{cases}-V & y\le -b/2,\\ 2Vy/b & |y|<b/2,\\ V & y\ge b/2.\end{cases}$$

Consider two-dimensional linear disturbances that displace the two corners of the profile without changing the vorticity within each layer. A normal mode has the factor $e^{i(kx+nt)}$, with time $t$, real wavenumber $k>0$ and $n\in\mathbb C$. Growth means $\operatorname{Im}n<0$ in this convention.

The transverse velocity amplitude $v$ decays as $y\to\pm\infty$ and has the form $Ae^{ky}+Be^{-ky}$ with separate complex coefficients in each open layer. At each corner $y=a$, match the normal displacement and pressure: for a common displacement amplitude $H_a$ on both sides,

$$v(a^-)=v(a^+)=i(n+kU(a))H_a,\qquad \big[(U+n/k)v'-U'v\big]_a=0.$$

At the displaced interface, tangential velocity must also be continuous, so no extra vortex sheet is introduced. Impose this condition even when $n+kU(a)=0$:

$$[v']_a=ik[U']_a H_a.$$

Here primes denote $y$ derivatives and brackets denote the upper trace minus the lower trace. In Rayleigh's displacement formulation, put $q=kb$ and write $H_+,H_-$ for the complex amplitudes at $b/2,-b/2$, respectively. The mode equations require a nonzero pair satisfying

$$\begin{aligned}
(q-1+nb/V)H_+ + e^{-q}H_- &= 0,\\
e^{-q}H_+ + (q-1-nb/V)H_- &= 0.
\end{aligned}$$

A mode exists for a given $n$ if and only if

$$n^2=\frac{V^2}{b^2}\big[(kb-1)^2-e^{-2kb}\big].$$

A growing mode exists if and only if $(1-q)^2<e^{-2q}$. Equivalently, the unstable band is $0<q<q_*$, where $q_*$ is the unique positive root of

$$q-1=e^{-q}.$$

## Depends on

None.

## Proof depends on

- [Addition law for the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Value of the complex exponential at zero](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)
- [Modulus of the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Derivative of the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Remarks

The source's claims beyond the statement above. Rayleigh estimates the peak growth at $kb\approx0.8$ and the cutoff at $kb\approx1.3$ (p. 480, table after (30) and following paragraph). Chua gives about $0.4$ and $0.64$, respectively, using $\alpha=kb/2$ (pp. 26–27).

## Sources

- Lord Rayleigh, [*On the stability, or instability, of certain fluid motions*](https://archive.org/details/cu31924073426870/page/474/mode/2up), Proc. London Math. Soc. **11** (1880), 57–70, reprinted in *Scientific Papers*, vol. 1 (Cambridge, 1899), art. 66, pp. 475, 477–480, (2)–(3), (15)–(30) and table; pp. 485–486, (51)–(55) and the restriction on vorticity.
- Horace Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb/page/670/mode/2up), 6th ed. (1932, Dover printing 1945), §367, pp. 670–672, (1)–(15), especially (6), the pressure and tangential velocity conditions after (9), and the dispersion relation (14). Here $2h=b$, $\mathrm{u}=V$ and $\sigma=n$ in Lamb's notation.
- Dexter Chua, [*Part III — Hydrodynamic Stability*](https://dec41.user.srcf.net/notes/III_M/hydrodynamic_stability.pdf), Michaelmas 2017 notes for C. P. Caulfield's course, “Piecewise-linear profiles”, pp. 25–27, matching conditions, constant-density example and dispersion plot. The dimensional phase speed is $-n/k$ here.
