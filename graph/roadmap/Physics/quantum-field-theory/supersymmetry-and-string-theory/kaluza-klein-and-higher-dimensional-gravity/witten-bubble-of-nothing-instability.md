# Witten's bubble of nothing

Double analytic continuation of the five-dimensional Schwarzschild metric gives a smooth Ricci-flat Lorentzian metric asymptotic to $\mathbb{R}^{1,3}\times S^1$ with zero energy, in which the circle shrinks to a point on a two-sphere whose radius $R\cosh\tau$ grows without bound: Witten's bubble of nothing, a decay of the Kaluza–Klein vacuum.

**The metric.** Let $R>0$. In coordinates $r>R$, $\tau\in\mathbb{R}$, a point of the unit sphere $S^2$ with round metric $d\Omega_2^2$, and $\chi\in\mathbb{R}/2\pi R\,\mathbb{Z}$, put

$$
ds^2=\Big(1-\frac{R^2}{r^2}\Big)^{-1}dr^2+r^2\big(-d\tau^2+\cosh^2\tau\,d\Omega_2^2\big)+\Big(1-\frac{R^2}{r^2}\Big)d\chi^2 .
$$

It arises from the five-dimensional Schwarzschild–Tangherlini metric $-(1-R^2/r^2)\,dt^2+(1-R^2/r^2)^{-1}dr^2+r^2(d\theta^2+\sin^2\theta\,d\Omega_2^2)$ by the substitutions $t=i\chi$ and $\theta=\frac\pi2+i\tau$, under which $dt^2\mapsto-d\chi^2$, $d\theta^2\mapsto-d\tau^2$ and $\sin\theta\mapsto\cosh\tau$.

**Theorem.**

1. **Smoothness.** With $\varrho=\sqrt{r^2-R^2}$ and $\psi=\chi/R\in\mathbb{R}/2\pi\mathbb{Z}$, the metric becomes $d\varrho^2+\frac{R^2\varrho^2}{R^2+\varrho^2}\,d\psi^2+(R^2+\varrho^2)(-d\tau^2+\cosh^2\tau\,d\Omega_2^2)$. In Cartesian coordinates $(a,b)=(\varrho\cos\psi,\varrho\sin\psi)$ it is

    $$
    ds^2=da^2+db^2-\frac{(a\,db-b\,da)^2}{R^2+a^2+b^2}+(R^2+a^2+b^2)\big(-d\tau^2+\cosh^2\tau\,d\Omega_2^2\big),
    $$

    which extends to a real-analytic Lorentzian metric on $X=\mathbb{R}^2\times\mathbb{R}\times S^2$, including the locus $a=b=0$ where $r=R$. The extension is smooth precisely because $\chi$ has period $2\pi R$; any other period leaves a conical singularity at $r=R$.
2. **Ricci-flatness.** The metric satisfies $\mathrm{Ric}=0$ on $X$.
3. **Asymptotics.** As $r\to\infty$ the metric differs from $dr^2+r^2(-d\tau^2+\cosh^2\tau\,d\Omega_2^2)+d\chi^2$ by terms whose coefficients in the coordinates $(r,\tau,\chi)$ and on $S^2$ are $O(R^2/r^2)$. Under $x^0=r\sinh\tau$, $\vec x=r\cosh\tau\,\omega$ ($\omega\in S^2$) that comparison metric is the flat metric of $\mathbb{R}^{1,3}\times S^1$ on the region $|\vec x|>|x^0|$, with a circle of circumference $2\pi R$.
4. **Zero energy.** The hypersurface $\Sigma=\{\tau=0\}$ is totally geodesic, and its induced metric

    $$
    h=\Big(1-\frac{R^2}{r^2}\Big)^{-1}dr^2+r^2\,d\Omega_2^2+\Big(1-\frac{R^2}{r^2}\Big)d\chi^2
    $$

    is a complete Riemannian metric on $\Sigma\cong\mathbb{R}^2\times S^2$. In asymptotic Cartesian coordinates on $\mathbb{R}^3\times S^1$ its deviation from the flat metric is $O(r^{-2})$ with first derivatives $O(r^{-3})$, so the Kaluza–Klein analogue of the [ADM energy](../../../relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md), a limit of flux integrals over $S^2_r\times S^1$ whose area grows like $r^2$, vanishes.
5. **The bubble.** The locus $r=R$ is a timelike hypersurface $\{0\}\times\mathbb{R}\times S^2$ with induced metric $R^2(-d\tau^2+\cosh^2\tau\,d\Omega_2^2)$, three-dimensional de Sitter space of radius $R$. On it the $\chi$-circle has zero length, and the two-sphere at time $\tau$ has radius $R\cosh\tau$, which grows without bound as $|\tau|\to\infty$; no point of $X$ has $r<R$.
6. **Spin structure.** $X$ is simply connected, so it carries exactly one spin structure. Because the $\chi$-circles bound discs in the $(a,b)$-plane, that spin structure restricts to each $\chi$-circle as the bounding one, with spinors antiperiodic around $\chi$.

The theorem describes an exact solution of the five-dimensional vacuum Einstein equations; whether the Kaluza–Klein vacuum it decays from describes nature is outside the statement.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Witten, "Instability of the Kaluza–Klein vacuum", *Nuclear Physics B* 195 (1982), 481–492. [doi:10.1016/0550-3213(82)90007-4](https://doi.org/10.1016/0550-3213%2882%2990007-4)
- F. R. Tangherlini, "Schwarzschild field in n dimensions and the dimensionality of space problem", *Il Nuovo Cimento* 27 (1963), 636–651.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.12.
