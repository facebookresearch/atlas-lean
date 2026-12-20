# Varicose and sinuous modes of Rayleigh's broken-line jet

Let $V,b>0$. A planar jet of full thickness $2b$ flows through an otherwise stationary inviscid incompressible fluid of constant density. The base velocity on the $xy$-plane is $(U(y),0)$, where

$$U(y)=\begin{cases}V(1-|y|/b)& |y|<b,\\ 0& |y|\ge b.\end{cases}$$

Consider two-dimensional linear disturbances that move the interfaces at $y=b,0,-b$ while preserving each layer's constant vorticity. A normal mode has the factor $e^{i(kx+nt)}$, with time $t$, real wavenumber $k>0$, wavelength $\lambda=2\pi/k$ and $n\in\mathbb C$. A mode grows if $\operatorname{Im}n<0$ and is neutral if $n$ is real.

The transverse velocity amplitude $v$ tends to zero at both infinities. In each open layer it is a linear combination of $e^{ky}$ and $e^{-ky}$ with complex coefficients. Across each corner $y=a$ the normal displacement and pressure are continuous: the two sides share a displacement amplitude $H_a$ and satisfy

$$v(a^-)=v(a^+)=i(n+kU(a))H_a,\qquad \big[(U+n/k)v'-U'v\big]_a=0.$$

At the displaced interface, tangential velocity must also be continuous, so no extra vortex sheet is introduced. Impose this condition even when $n+kU(a)=0$:

$$[v']_a=ik[U']_a H_a.$$

Here primes denote $y$ derivatives and brackets denote the upper trace minus the lower trace. Write $H_+,H_0,H_-$ for the complex amplitudes at $b,0,-b$, respectively. Set $q=kb$, $\gamma=e^{-q}$ and $m=1+2bn/V$. In Rayleigh's displacement formulation a mode is a nonzero triple solving

$$\begin{pmatrix}
m & -2\gamma & \gamma^2\\
\gamma & m+2q-3 & \gamma\\
\gamma^2 & -2\gamma & m
\end{pmatrix}
\begin{pmatrix}H_+\\H_0\\H_-\end{pmatrix}=0.$$

The **varicose** mode preserves reflection symmetry: $H_0=0$ and $H_-=-H_+$. It is neutral for every $k>0$, with

$$n=-\frac{V}{2b}(1-e^{-2kb}).$$

For **sinuous** modes the edges move together, $H_-=H_+$. Their dispersion relation is

$$m^2+(2q-3+\gamma^2)m+\gamma^2(1+2q)=0.$$

There is a growing sinuous mode for all sufficiently large $\lambda/(2b)$. For all sufficiently small positive $\lambda/(2b)$ both sinuous roots are real.

## Depends on

None.

## Proof depends on

- [Addition law for the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Value of the complex exponential at zero](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)
- [Modulus of the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Derivative of the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Remarks

The source's claims beyond the statement above. Rayleigh's numerical table puts the fastest growth of the sinuous disturbance at a wavelength of roughly $2.5$ times the full jet width $2b$ (p. 482, table for (38) and following sentence).

## Sources

- Lord Rayleigh, [*On the stability, or instability, of certain fluid motions*](https://archive.org/details/cu31924073426870/page/480/mode/2up), Proc. London Math. Soc. **11** (1880), 57–70, reprinted in *Scientific Papers*, vol. 1 (Cambridge, 1899), art. 66, pp. 475, 477–479, (2)–(3), (15)–(27) for the model and kinematics; pp. 480–482, (31)–(38) and table for the jet; pp. 485–486, (51)–(55) and the restriction on vorticity. Here $H_+,H_0,H_-$ denote Rayleigh's $H,H',H''$.
- Horace Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb/page/671/mode/2up), 6th ed. (1932, Dover printing 1945), §367, pp. 670–671, (1)–(9), especially (6) and the pressure and tangential velocity conditions after (9), with $\sigma=n$.
- Smyth, W. D., and Carpenter, J. R., [*Instability in Geophysical Flows*, supplementary note 15, *Wave resonance in a jet*](https://drupal-s3fs-prod.s3.eu-west-1.amazonaws.com/resources/academic/7615/4989/0407/Smyth_Carpenter_Instability_NOTES_A15.pdf), Cambridge University Press (2019), p. 1, Fig. 1, for the sinuous displacement pattern.
