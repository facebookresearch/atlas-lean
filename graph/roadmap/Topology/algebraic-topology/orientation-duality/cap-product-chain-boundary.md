# Boundary of a singular chain capped with a cochain

Let $X$ be a topological space, $R$ a commutative ring with unit, and $0\le q\le p$ integers. Let $C_j(X;R)$ be the free $R$-module on continuous maps from the standard $j$-simplex to $X$, and let $C^j(X;R)=\operatorname{Hom}_R(C_j(X;R),R)$. Use the alternating face boundary $d$, with $d=0$ in degree zero, and the coboundary $\delta\varphi(b)=\varphi(db)$. For a singular $p$-simplex $\sigma$ with ordered domain vertices $v_0,\ldots,v_p$, set $\sigma\frown\varphi=\varphi(\sigma|_{[v_0,\ldots,v_q]})\,\sigma|_{[v_q,\ldots,v_p]}$ for $\varphi\in C^q(X;R)$, where face restrictions use the listed vertex order. Extend the cap product $R$-bilinearly and take it to be zero when the cochain degree exceeds the chain degree. Then for every $a\in C_p(X;R)$ and $\varphi\in C^q(X;R)$,

$$
d(a\frown\varphi)=(-1)^q\bigl((da)\frown\varphi-a\frown(\delta\varphi)\bigr).
$$

## Depends on

- [Singular cohomology with coefficients in an abelian group](../homology-cohomology/singular-cohomology-coefficients.md)

## Proof depends on

None.

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (2015 corrected reprinting), §3.3, “The Duality Theorem,” cap product boundary calculation, pp. 239–240.
