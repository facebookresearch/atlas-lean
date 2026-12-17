# Cutoff Schwarzschild mass tail

Use the standard coordinates $(x^0,x^1,x^2,x^3)=(t,x)$ on the half-space $t\ge 0$ of Minkowski spacetime, and put $r=|x|$, the Euclidean spatial radius. Let $M\ge 0$ be the mass parameter in the convention where the asymptotically flat spatial metric has components $\bar g_{ij}=\delta_{ij}+M\delta_{ij}/r+o(r^{-1})$ as $r\to\infty$, for $i,j\in\{1,2,3\}$. Fix a smooth function $\chi$ on $[0,\infty)$ that is zero on $[0,1/2]$ and one on $[3/4,\infty)$. The cutoff mass tail is the covariant symmetric two-tensor whose components for $t>0$ and $r>0$ are

$$
h^0_{\mu\nu}(t,x)=\frac{M}{r}\chi(r)\chi(r/t)\delta_{\mu\nu},\qquad \mu,\nu\in\{0,1,2,3\}.
$$

Here $\delta_{\mu\nu}$ is the Kronecker delta, not the Lorentzian metric. At $t=0$ and $r>0$ use the same formula with $\chi(r/t)$ replaced by $1$; at $r=0$ set $h^0=0$.

## Depends on

- [Asymptotically flat manifolds and ADM mass](asymptotically-flat-initial-data-and-adm-mass.md)
- [Minkowski](../conformal-compactification-of-minkowski-space/minkowski.md)

## Proof depends on

None.

## Sources

- H. Lindblad and I. Rodnianski, "The global stability of Minkowski space-time in harmonic gauge", Annals of Mathematics 171 (2010), 1401–1477, https://doi.org/10.4007/annals.2010.171.1401, §2, (2.6) and the mass discussion on p. 1411; §9, (9.3)–(9.4).
