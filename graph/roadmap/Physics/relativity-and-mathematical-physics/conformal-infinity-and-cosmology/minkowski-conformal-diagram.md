# Conformal diagram of Minkowski space

**Theorem.** With $p = \arctan(t + r)$ and $q = \arctan(t - r)$, the Minkowski metric equals the Einstein static metric divided by $4 \cos^2 p \cos^2 q$, so Minkowski space is conformal to the region $|T| + R < \pi$ of the Einstein static universe. Null, timelike and spatial infinity form the zero set of $\cos T + \cos R$ in the closure of that region.

Setting. Use signature $(-, +, +, +)$ and polar coordinates, $\eta = -dt^2 + dr^2 + r^2 d\Omega^2$ on $t \in \mathbb{R}$, $r > 0$, where $d\Omega^2$ is the round metric of $S^2$. Put $T = p + q$, $R = p - q$ and

$$
\hat g = -dT^2 + dR^2 + \sin^2 R \, d\Omega^2, \qquad \Omega = 2 \cos p \cos q .
$$

1. $(t, r) \mapsto (T, R)$ is a diffeomorphism from $\{t \in \mathbb{R},\ r > 0\}$ onto $\{(T, R) : 0 < R < \pi,\ |T| + R < \pi\}$.
2. $\eta = \Omega^{-2} \hat g$ there, with $\Omega > 0$.
3. $\Omega$ extends continuously to the closure of the region as $\cos T + \cos R$, and vanishes exactly on $|T| + R = \pi$. This zero set is not the whole boundary of the region in the $(T, R)$-plane: the edge $R = 0$, $|T| < \pi$ represents the axis $r = 0$, where $\Omega = 1 + \cos T > 0$. The zero set consists of future null infinity $\mathscr{I}^{+} = \{T + R = \pi,\ 0 < R < \pi\}$, past null infinity $\mathscr{I}^{-} = \{R - T = \pi,\ 0 < R < \pi\}$, the points $i^{\pm} = (\pm\pi, 0)$ and the point $i^0 = (0, \pi)$; on $\mathscr{I}^{\pm}$ the differential $d\Omega$ is nonzero.

## Expansion

With $u = t - r = \tan q$ and $v = t + r = \tan p$, $-dt^2 + dr^2 = -du\, dv = -\sec^2 p \sec^2 q\, dp\, dq$, while $-dT^2 + dR^2 = -4\, dp\, dq$; and $r = (\tan p - \tan q)/2 = \sin R / (2 \cos p \cos q)$. Both factors give $\Omega^{-2}$. The range follows from $p, q \in (-\pi/2, \pi/2)$ and $p > q$. Part 3 is the model of Penrose's asymptotic simplicity: a conformal factor vanishing on a null boundary with nonzero gradient. In the [conformal compactification](compactified-minkowski-space.md), with $x = (t, r\,n)$ for a unit vector $n$, the embedding $\iota(x) = [x : 1 : t^2 - r^2]$ of that page has limits $[\tfrac12 : \tfrac12 n : 0 : u]$ along $\mathscr{I}^{+}$ ($v \to \infty$ at fixed $u$), $[\tfrac12 : -\tfrac12 n : 0 : v]$ along $\mathscr{I}^{-}$ ($u \to -\infty$ at fixed $v$) and $[0 : 0 : 1]$ at $i^{+}$, $i^0$ and $i^{-}$. So the compactification identifies the point of $\mathscr{I}^{-}$ with parameters $(v, n)$ with the point of $\mathscr{I}^{+}$ with retarded time $u=v$ and direction $-n$, and the three points $i^{\pm}$, $i^0$ with one point; the image of the boundary is the light cone of $[0 : 0 : 1]$.

## Sources

- R. Penrose, "Asymptotic properties of fields and space-times", Physical Review Letters 10 (1963), 66–68. https://doi.org/10.1103/PhysRevLett.10.66
- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973, Chapter 5. https://doi.org/10.1017/CBO9780511524646
- D. Tong, *Lectures on General Relativity*, University of Cambridge, Michaelmas Term 2019, Section 4.4.2, “Penrose Diagrams”, Minkowski space in $d = 3 + 1$: the conformally rescaled metric (4.37) in the coordinates $\tilde u = q$, $\tilde v = p$ and the range $-\pi/2 \le \tilde u \le \tilde v \le \pi/2$; eq. (4.39) writes the round metric of $S^3$ as $d\chi^2 + \sin^2\chi\, d\Omega_2^2$. https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf
