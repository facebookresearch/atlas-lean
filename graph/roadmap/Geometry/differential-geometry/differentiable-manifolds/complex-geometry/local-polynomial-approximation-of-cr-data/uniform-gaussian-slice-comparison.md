# Uniform comparison of Gaussian integrals on CR slices

**Lemma (Lebl, §3.3, equation (3.1) and Claim 3.3.6, pp. 122–123).** Let $n\ge1$ and $r,d>0$. Use Euclidean norms for vectors and the induced Euclidean operator norms for matrices. On a neighborhood of $P=\{(x,s)\in\mathbb R^n\times\mathbb R^{n-1}:\|x\|\le r,\ \|s\|\le d\}$, let $z(x,s)=x+i\varphi(x,s)$ parametrize a smooth real hypersurface, where $\varphi(x,s)=(s,\psi(x,s))$ for a smooth real function $\psi$. Write $D_x z(x,s)=I+iD_x\varphi(x,s)$ for its derivative in the $x$ variables. Let $L\ge 0$, and assume $\|D_x\varphi\|\le1/4$ and $\|D_s\varphi\|\le L$ on $P$, with $2Ld\le r/16$. Let $f$ be smooth CR on the graph, meaning that the tangential antiholomorphic directions annihilate it. Let $g:\mathbb R^n\to[0,1]$ be smooth, equal to one for $\|x\|\le r/2$ and to zero for $\|x\|\ge r$. Put $q(\zeta)=\sum_{j=1}^n \zeta_j^2$ for $\zeta\in\mathbb C^n$. For positive integers $\ell$, $\|s\|\le d$, and $w\in\mathbb C^n$, set

$$
G_{\ell,s}(w)=\left(\frac{\ell}{\pi}\right)^{n/2}\int_{\|x\|\le r}e^{-\ell q(w-z(x,s))}g(x)f(z(x,s))\det D_xz(x,s)\,dx.
$$

There is a constant $C$ independent of $\ell$, $s$, and $w$ such that, for all $\|s\|\le d$ and all $w=z(u,v)$ with $\|u\|\le r/4$ and $\|v\|\le d$,

$$
|G_{\ell,s}(w)-G_{\ell,0}(w)|\le C\ell^{n/2}e^{-\ell r^2/64}.
$$

## Depends on

- [Bar Deriv Along](../../../../../Analysis/complex-analysis/several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md)

## Proof depends on

- [The differential of a smooth CR function uses only restricted holomorphic coordinate differentials](differential-of-a-cr-function.md)

## Proof

Write $\omega=dz_1\wedge\cdots\wedge dz_n$ on the graph. Apply Stokes to the pullback of $(\ell/\pi)^{n/2}e^{-\ell q(w-z)}g f\omega$ under $(x,t)\mapsto z(x,ts)$ on $\{\|x\|\le r\}\times[0,1]$, oriented by $dt\wedge dx_1\wedge\cdots\wedge dx_n$. The side gives zero since $g=0$ there. The top and bottom integrals give $G_{\ell,s}(w)-G_{\ell,0}(w)$ because the restriction of $\omega$ to a slice has coefficient $\det D_xz$. The product $e^{-\ell q(w-z)}f$ is CR, so its product with $\omega$ is closed. Only the term containing $dg\wedge\omega$ remains in the exterior derivative.

On the support of $dg$, let $\Delta=\|x-u\|\ge r/4$. The derivative bounds give

$$
\|\varphi(u,v)-\varphi(x,ts)\|\le\Delta/4+2Ld\le\Delta/2.
$$

Since $q$ is the sum of coordinate squares,

$$
\operatorname{Re}q(w-z(x,ts))=\|u-x\|^2-\|\varphi(u,v)-\varphi(x,ts)\|^2\ge 3\Delta^2/4\ge r^2/64.
$$

The pullback coefficients of $f\,dg\wedge\omega$ are bounded uniformly on the fixed cylinder as $s$ ranges over its closed ball: the coefficients are continuous in $(x,t,s)$ on a compact set. Integrating the exponential bound on this cylinder gives the result, including the boundary values of $s$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5, §3.3, pp. 120–121 for the graph and cutoff; equation (3.1), p. 122, and Claim 3.3.6, pp. 122–123, for the Stokes comparison and its uniform bound.
