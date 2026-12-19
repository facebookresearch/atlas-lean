# Assembling one-parameter kernels in Lie group product coordinates

**Lemma (Lie group case of Francis, Lemmas 9–11).** Let $G$ be a real Lie group with identity $e$ and right Haar measure $\lambda$. Fix an ordered basis $X_1,\ldots,X_d$ of its Lie algebra and an open neighborhood $W$ of $e$. For a smooth left action of $G$ on a manifold $M$, write

$$
(A_i(f)\psi)(m)=\int_{\mathbb{R}} f(-t)\psi(\exp(tX_i)\cdot m)\,dt,\qquad (A_G(F)\psi)(m)=\int_G F(h^{-1})\psi(h\cdot m)\,d\lambda(h).
$$

There is $\varepsilon>0$ such that, for every choice of $f_1,\ldots,f_d\in C_c^\infty(\mathbb{R})$ supported in $(-\varepsilon,\varepsilon)$, there is $F\in C_c^\infty(G)$ supported in $W$ satisfying $A_G(F)\psi=A_d(f_d)\cdots A_1(f_1)\psi$ for every such action and every $\psi\in C_c^\infty(M)$.

**Proof.** Write $t=(t_1,\ldots,t_d)$ and $u(t)=\exp(t_1X_1)\cdots\exp(t_dX_d)$. Its differential at $0$ sends the standard basis to $X_1,\ldots,X_d$. Choose $\varepsilon$ so that $u$ is a diffeomorphism from $U=(-\varepsilon,\varepsilon)^d$ onto its image and $u(U)^{-1}\subset W$. In these coordinates write the pullback of $\lambda$ as $\rho(t)\,dt_1\cdots dt_d$ with $\rho$ smooth and positive. Define $F$ on $u(U)^{-1}$ by

$$
F(u(t)^{-1})=\frac{\prod_{i=1}^d f_i(-t_i)}{\rho(t)}\qquad(t\in U).
$$

The product in the numerator has compact support inside $U$, so extension by zero gives a smooth compactly supported function on $G$. Changing variables $h=u(t)$ in $A_G(F)$ cancels the Haar density and leaves the integral of $\prod_{i=1}^d f_i(-t_i)\,\psi(u(t)\cdot m)$ over $U$. This is also the iterated integral for $A_d(f_d)\cdots A_1(f_1)\psi$: the outermost operator acts on $m$ first, so the group factors in the argument of $\psi$ appear in the displayed order of $u(t)$. The formula for $F$ uses no data from the action on $M$.

In the proof of Theorem 12, the flow factorization is iterated on the remaining test functions, preserving their support containment at each step. This lemma replaces each resulting product of one-parameter operators by a single group kernel. For left multiplication on $G$, equation (4) identifies the integrated action with convolution.

## Depends on

- [Lie groups: the exponential map, closed subgroups and maximal compact subgroups](../../lie-and-topological-representations/lie-groups-exponential-map-and-maximal-compact-subgroups.md), for the exponential map and product coordinates

## Sources

- M. Francis, *A Dixmier-Malliavin theorem for Lie groupoids*, [arXiv:2009.13760v1](https://arxiv.org/pdf/2009.13760v1), §3, equations (4) and (6) (pp. 9–10); §4, Lemmas 9–11 and their proofs (pp. 11–13); and §5, proof of Theorem 12 (p. 14).
