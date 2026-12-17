# The normalized Schrödinger operator for a symplectic automorphism

Let $F$ be a local field of characteristic different from $2$, and let $\psi$ be a nontrivial continuous character of its additive group with values in the complex unit circle. Let $W$ be a finite-dimensional $F$-vector space with nondegenerate alternating form $\langle\cdot,\cdot\rangle$ and a decomposition $W=W^+\oplus W^-$ into complementary maximal isotropic subspaces. Fix a positive Haar measure on the additive group of $W^+$. Write $\mathcal S(W^+)$ for the complex-valued, locally constant, compactly supported functions when $F$ is non-archimedean, and for the complex-valued smooth functions on the underlying real vector space whose derivatives of every order, including order zero, decrease faster than every inverse power of the norm when $F$ is archimedean.

Use the Heisenberg group $H(W)=W\times F$ with multiplication $(w,t)(w',t')=(w+w',t+t'+\tfrac12\langle w,w'\rangle)$. Its Schrödinger representation with central character $\psi$ acts on $\mathcal S(W^+)$ by

$$
(\rho(u+v,t)\phi)(x)=\psi\!\left(t+\langle x,v\rangle+\tfrac12\langle u,v\rangle\right)\phi(x+u),
$$

for $u,x\in W^+$, $v\in W^-$, and $t\in F$.

Let $g$ be an $F$-linear automorphism preserving the form, acting on the right. Write its blocks by $(u+v)g=(ua+vc)+(ub+vd)$ for $u\in W^+$ and $v\in W^-$, with the first summand in $W^+$ and the second in $W^-$. Put $K_g=\{v\in W^-:vc=0\}$. For every positive Haar measure $\mu$ on the additive quotient $W^-/K_g$, the following integral is independent of the choice of representative $v$ of $\bar v$, converges absolutely for every $x\in W^+$ and $\phi\in\mathcal S(W^+)$, and defines a complex-linear isomorphism $r_{\psi,\mu}(g):\mathcal S(W^+)\to\mathcal S(W^+)$:

$$
(r_{\psi,\mu}(g)\phi)(x)=\int_{W^-/K_g}
\psi\!\left(\tfrac12\langle xa,xb\rangle+\langle vc,xb\rangle+\tfrac12\langle vc,vd\rangle\right)
\phi(xa+vc)\,d\mu(\bar v).
$$

It satisfies $\rho(h)r_{\psi,\mu}(g)=r_{\psi,\mu}(g)\rho(h^g)$ for every $h=(w,t)\in H(W)$, where $h^g=(wg,t)$. There is exactly one positive Haar measure $\mu_g$ on the quotient for which $r_{\psi,\mu_g}(g)$ extends to a unitary operator on $L^2(W^+)$ with respect to the fixed Haar measure on $W^+$. Denote this normalized operator by $r_\psi(g)$. The formula includes $c=0$, when the quotient is a single point.

## Depends on

- [Stone–von Neumann theorem for Heisenberg groups over local fields](stone-von-neumann-theorem.md)

## Proof depends on

None.

## Sources

- C. Wu, "Irreducibility of theta lifting for unitary groups", arXiv:1409.0770v1 (2014), §2.1, pp. 3–4, equations (2.1)–(2.4).
