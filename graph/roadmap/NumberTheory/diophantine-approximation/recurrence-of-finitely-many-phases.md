# At arbitrarily large times, finitely many phases $e^{i\omega_jt}$ are simultaneously close to $1$

Let $m\ge1$, let $\omega_1,\dots,\omega_m$ be real numbers, and let $\varepsilon>0$ and $T\ge0$. There is a real $t\ge T$ with

$$|e^{i\omega_jt}-1|<\varepsilon\qquad(j=1,\dots,m).$$

Consequently, for positive reals $p_1,\dots,p_m$ there are arbitrarily large $t$ with $\operatorname{Re}\sum_jp_je^{i\omega_jt}\ge(1-\varepsilon)\sum_jp_j$; in particular $\limsup_{t\to\infty}\bigl|\sum_jp_je^{i\omega_jt}\bigr|=\sum_jp_j$.

The statement is a form of the classical simultaneous approximation theorem of Dirichlet, read on the unit circle.

## Depends on

- [Power series of the exponential function](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the complex exponential.

## Proof depends on

- [A map to a smaller finite set has a collision](../../Combinatorics/elementary-enumeration/pigeonhole-principle/a-map-to-a-smaller-finite-set-has-a-collision.md): for $N^m+1$ indices labelled by $N^m$ cubes.
- [The complex exponential is holomorphic and equal to its own derivative](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): continuity of $\theta\mapsto e^{i\theta}$ at $0$.
- [Equality of unit-circle exponentials](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md): the period $2\pi$ of $\theta\mapsto e^{i\theta}$.
- [Addition law for the complex exponential](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): for $e^{i\omega_j(t'-t)}=e^{i\omega_jt'}e^{-i\omega_jt}$.

## Expansion

- Formalize the simultaneous recurrence of finitely many phases.

## Sources

- The result is derived here.
