# Witten's bubble of nothing

Double analytic continuation of the five-dimensional Schwarzschild metric gives an exact, smooth, Ricci-flat Lorentzian metric with zero energy, asymptotic to $\mathbb{R}^{1,3}\times S^1$ at spatial infinity, in which the circle shrinks to a point on a two-sphere of radius $R\cosh\tau$. Witten interprets it as the endpoint of a semiclassical decay of the Kaluza–Klein vacuum.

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

    which extends to a real-analytic [Lorentzian metric](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md) on the five-manifold $X=\mathbb{R}^2\times\mathbb{R}\times S^2$, including the locus $a=b=0$ where $r=R$. The extension is smooth precisely because $\chi$ has period $2\pi R$; any other period leaves a conical singularity at $r=R$.
2. **Ricci-flatness.** The [Ricci curvature](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/ricci.md) of the metric vanishes on $X$.
3. **Asymptotics.** As $r\to\infty$ the metric differs from $dr^2+r^2(-d\tau^2+\cosh^2\tau\,d\Omega_2^2)+d\chi^2$ by terms whose coefficients in the coordinates $(r,\tau,\chi)$ and on $S^2$ are $O(R^2/r^2)$. Under $x^0=r\sinh\tau$, $\vec x=r\cosh\tau\,\omega$ ($\omega\in S^2$) that comparison metric is the flat metric of $\mathbb{R}^{1,3}\times S^1$ on the region $|\vec x|>|x^0|$, with a circle of circumference $2\pi R$. In particular every slice of constant $\tau$ is asymptotic to flat $\mathbb{R}^3\times S^1$ at spatial infinity.
4. **Zero energy.** The hypersurface $\Sigma=\{\tau=0\}$ is totally geodesic, and its induced metric

    $$
    h=\Big(1-\frac{R^2}{r^2}\Big)^{-1}dr^2+r^2\,d\Omega_2^2+\Big(1-\frac{R^2}{r^2}\Big)d\chi^2
    $$

    is a complete Riemannian metric on $\Sigma\cong\mathbb{R}^2\times S^2$. Let $(x^1,x^2,x^3)$ be Cartesian coordinates on the $\mathbb{R}^3$ factor at infinity, with $r=|\vec x|$, and $x^4=\chi$. In these coordinates $h_{ij}-\delta_{ij}=O(r^{-2})$ and $\partial_kh_{ij}=O(r^{-3})$ for $i,j,k\in\{1,2,3,4\}$. The Kaluza–Klein energy, the analogue of the [ADM mass](../../../relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md) for data asymptotic to $\mathbb{R}^3\times S^1$, is

    $$
    E=\frac{1}{16\pi G_5}\lim_{r\to\infty}\oint_{S^2_r\times S^1}\sum_{i,j=1}^{4}\big(\partial_jh_{ij}-\partial_ih_{jj}\big)\,\nu^i\,dS ,
    $$

    where $G_5>0$ is the five-dimensional Newton constant, $S^2_r=\{|\vec x|=r\}$, $\nu$ is the outward unit normal of $S^2_r$ in $\mathbb{R}^3$ (so $\nu^4=0$), $dS$ is the flat area element of $S^2_r\times S^1$, and units have the speed of light equal to $1$. The integrand is $O(r^{-3})$ and the area of $S^2_r\times S^1$ is $8\pi^2Rr^2$, so $E=0$, the energy of the Kaluza–Klein vacuum $\mathbb{R}^{1,3}\times S^1$.
5. **The bubble.** The locus $r=R$ is the three-dimensional timelike submanifold $\{0\}\times\mathbb{R}\times S^2$ of $X$, of codimension $2$, with induced metric $R^2(-d\tau^2+\cosh^2\tau\,d\Omega_2^2)$: three-dimensional de Sitter space of radius $R$. There the $\chi$-circle has shrunk to a point, and the two-sphere at time $\tau$ has radius $R\cosh\tau$, which grows without bound as $|\tau|\to\infty$. No point of $X$ has $r<R$.
6. **Spin structure.** $X$ deformation retracts onto $S^2$, so it is simply connected and $w_2(X)$ is the restriction to $S^2$ of $w_2(TX)$, which equals $w_2(TS^2)=0$ because $TX|_{S^2}$ is $TS^2$ plus a trivial bundle. Hence $X$ carries a spin structure, and it is unique. Because the $\chi$-circles bound discs in the $(a,b)$-plane, it restricts to each $\chi$-circle as the bounding spin structure, with spinors antiperiodic around $\chi$.

The theorem describes an exact solution of the five-dimensional vacuum Einstein equations. Witten reads it as the Lorentzian continuation, from the slice $\tau=0$, of a Euclidean bounce (the five-dimensional Euclidean Schwarzschild metric), hence as the endpoint of a semiclassical decay of the Kaluza–Klein vacuum; that interpretation is not part of the theorem, and whether that vacuum describes nature is outside the statement.

## Depends on

- [Asymptotically flat manifolds and ADM mass](../../../relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)
- [Lorentzian metric](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Ricci curvature of a spacetime](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/ricci.md)

## Proof depends on

- [Asymptotically flat manifolds and ADM mass](../../../relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)
- [Lorentzian metric](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Ricci curvature of a spacetime](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/ricci.md)

## Sources

- E. Witten, "Instability of the Kaluza–Klein vacuum", *Nuclear Physics B* 195 (1982), 481–492. [doi:10.1016/0550-3213(82)90007-4](https://doi.org/10.1016/0550-3213%2882%2990007-4)
- F. R. Tangherlini, "Schwarzschild field in n dimensions and the dimensionality of space problem", *Il Nuovo Cimento* 27 (1963), 636–651.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §§31.11–31.12.
