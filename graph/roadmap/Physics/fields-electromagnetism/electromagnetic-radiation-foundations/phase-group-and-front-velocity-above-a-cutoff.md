# Phase, group and front velocity for the dispersion relation $\omega^2 = c^2k^2 + \omega_c^2$

For waves with $\omega^2 = c^2k^2 + \omega_c^2$, as in a waveguide above cutoff or a cold plasma, the phase velocity exceeds $c$, the group velocity is below $c$, their product is $c^2$, and no part of a signal travels faster than $c$.

Let $c > 0$ and $\omega_c > 0$, and let $\omega(k) = \sqrt{c^2k^2 + \omega_c^2}$ for $k > 0$. Then

$$v_p(k) = \frac{\omega(k)}{k} > c, \qquad v_g(k) = \frac{d\omega}{dk} = \frac{c^2k}{\omega(k)} < c, \qquad v_p\,v_g = c^2,$$

with $v_p \to \infty$, $v_g \to 0$ as $k \to 0^+$ (at cutoff) and $v_p, v_g \to c$ as $k \to \infty$. In terms of frequency, for $\omega > \omega_c$, $v_g = c\sqrt{1 - \omega_c^2/\omega^2}$.

The same relation is that of the Klein–Gordon equation $c^{-2}\partial_t^2 u - \nabla^2 u + (\omega_c/c)^2 u = f$. Its retarded solution with a source $f$ supported in a set $K$ vanishes outside the causal future of $K$, the set of points reachable from $K$ at speed at most $c$: a disturbance's front moves no faster than $c$, although its phase moves faster. This is an upper bound on the front speed; that the front actually travels at $c$ is a separate, sharp statement.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiate $\omega(k)$: both inequalities are $ck < \omega(k)$, which holds because $\omega_c > 0$, and the product is $c^2$. The front bound is the causal-support property of the retarded solution of the Klein–Gordon equation with mass parameter $\omega_c/c$, after rescaling time so that the speed is $1$. Which physical system has this relation (the TE$_{10}$ mode of a rectangular guide, with $\omega_c = \pi c/a$, or a cold plasma, with $\omega_c = \omega_p$) is a separate statement.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 24-4, Eqs. (24.25)–(24.28); free online edition, California Institute of Technology, [Chapter 24](https://www.feynmanlectures.caltech.edu/II_24.html).
- D. Tong, *Lectures on Electromagnetism*, University of Cambridge, [Section 4, “Electrodynamics”](https://www.damtp.cam.ac.uk/user/tong/em/em3.pdf), Section 4.3.
