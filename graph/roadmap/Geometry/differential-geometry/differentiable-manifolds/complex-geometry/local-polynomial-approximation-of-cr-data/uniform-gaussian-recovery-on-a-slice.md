# Uniform Gaussian recovery on the evaluation slice

**Lemma (Lebl, §3.3, Claim 3.3.7 and Exercise 3.3.8, pp. 124–125).** Let $n\ge1$ and $r,d>0$. Use Euclidean norms for vectors and the induced Euclidean operator norm for $D_x\varphi$. Let $z(x,s)=x+i\varphi(x,s)$, with $\varphi(x,s)=(s,\psi(x,s))$ for a smooth real-valued function $\psi$, parametrize a smooth real hypersurface on a neighborhood of $P=\{(x,s)\in\mathbb R^n\times\mathbb R^{n-1}:\|x\|\le r,\ \|s\|\le d\}$. Write $D_x z(x,s)=I+iD_x\varphi(x,s)$ for its derivative in the $x$ variables, and assume $\|D_x\varphi\|\le1/4$ on $P$. Let $f$ be a smooth CR function on the graph, and let $g:\mathbb R^n\to[0,1]$ be smooth, equal to one for $\|x\|\le r/2$ and to zero for $\|x\|\ge r$. Write $q(v)=\sum_{j=1}^n v_j^2$ for $v\in\mathbb C^n$. As the positive integer $\ell$ tends to infinity,

$$
\left(\frac{\ell}{\pi}\right)^{n/2}\int_{\|x\|\le r}e^{-\ell q(z(u,s)-z(x,s))}g(x)f(z(x,s))\det D_xz(x,s)\,dx\longrightarrow f(z(u,s))
$$

uniformly for $\|u\|\le r/4$ and $\|s\|\le d$.

## Depends on

- [Bar Deriv Along](../../../../../Analysis/complex-analysis/several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md)

## Proof depends on

- [Complex matrix Gaussian normalization](complex-matrix-gaussian-normalization.md)

## Proof

Set $b(x,s)=g(x)f(z(x,s))\det D_xz(x,s)$ on $P$. Substitute $\xi=\sqrt\ell(x-u)$ and set $x_\ell=u+\xi/\sqrt\ell$. The rescaled integrand, apart from the constant $\pi^{-n/2}$, is

$$
\exp\!\left(-q\!\left(\xi+i\sqrt\ell\,[\varphi(x_\ell,s)-\varphi(u,s)]\right)\right)b(x_\ell,s)
$$

when $\|x_\ell\|\le r$, and zero otherwise. The derivative bound on the segment from $u$ to $x_\ell$ gives $\sqrt\ell\,\|\varphi(x_\ell,s)-\varphi(u,s)\|\le\|\xi\|/4$. Consequently the integrand has the parameter-independent bound $C e^{-15\|\xi\|^2/16}$, where $C=\sup_P|b|$.

For a fixed $R>0$ and all sufficiently large $\ell$, every $x_\ell$ with $\|\xi\|\le R$ lies in the cutoff plateau. Integrating $D_x\varphi$ along the segment from $u$ to $x_\ell$ and using its uniform continuity on $P$ shows that the scaled difference converges uniformly there to $D_x\varphi(u,s)\xi$. The amplitude also converges uniformly to $b(u,s)$. Hence the integrands converge uniformly on each $\xi$-ball, with $u,s$ ranging over the entire stated parameter set. Both the integrands and their limits have tails bounded by the same integrable Gaussian. Taking $R$ large and then $\ell$ large gives uniform convergence of the integrals.

The limiting integral is

$$
\pi^{-n/2}f(z(u,s))\int_{\mathbb R^n}e^{-q(A\xi)}\det A\,d\xi,\qquad A=I+iD_x\varphi(u,s).
$$

Here $g(u)=1$ and $D_xz(u,s)=A$. The real part of $A$ is the identity and its imaginary part has operator norm at most $1/4$, so complex Gaussian normalization makes the limiting value $f(z(u,s))$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5, §3.3, Claim 3.3.7, pp. 124–125, for the rescaling, Gaussian bound, and limiting integral; Exercise 3.3.8, p. 125, for the uniformity; Lemma 3.3.4 and Exercise 3.3.6, pp. 118–119, for the normalization at $I+iD_x\varphi$.
