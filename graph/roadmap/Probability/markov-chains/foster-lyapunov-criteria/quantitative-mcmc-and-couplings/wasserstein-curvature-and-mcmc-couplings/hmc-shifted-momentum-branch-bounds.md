# Branchwise distance bounds for shifted momentum coupling

Let $d\ge1$ be an integer, let $U\in C^1(\mathbb R^d;\mathbb R)$ have globally $L$-Lipschitz gradient for some $L>0$, and let $q_t(x,v)$ denote its exact Hamiltonian position at time $t$ from initial data $(x,v)$. Fix $\mathcal R>0$ and $T>0$ with

$$
LT^2\le\min\left\{\frac14,\frac{1}{256L\mathcal R^2}\right\},\qquad
\gamma=\min\{T^{-1},(4\mathcal R)^{-1}\}.
$$

For $x,y\in\mathbb R^d$ with $0<r=\|x-y\|<2\mathcal R$, write $z=x-y$ and $e=z/r$, using the Euclidean norm. Draw $\xi\sim N(0,I_d)$, with $I_d$ the identity matrix, and independently draw $V$ uniform on $(0,1)$. Let $G=e\cdot\xi$ and let $C$ be the event $V\le\min\{1,\varphi(G+\gamma r)/\varphi(G)\}$, where $\varphi$ is the standard normal density on $\mathbb R$. Set $\eta=\xi+\gamma z$ on $C$, and $\eta=\xi-2Ge$ on its complement $C^c$. Let $Z=q_T(x,\xi)-q_T(y,\eta)$.

On $C$, the free-flight comparison gives

$$
\|Z-(1-\gamma T)z\|\le LT^2r,\qquad
\|Z\|\le\left(1-\frac34\gamma T\right)r.
$$

On $C^c$ it gives

$$
\|Z-(r+2TG)e\|\le LT^2\max\{r,|r+2TG|\}.
$$

Moreover, $\mathbb P(C^c)\le\gamma r/\sqrt{2\pi}$. For the shift-branch bound, the two time restrictions give $LT^2\le1/4$ and $16L\mathcal R T\le1$, hence $LT^2\le\gamma T/4$. For the reflection-branch bound, the initial velocity difference is $2Ge$. On the diagonal $x=y$, one instead uses a common velocity and the output difference is zero.

## Depends on

- [Hamiltonian Monte Carlo and the leapfrog transition kernel](hamiltonian-monte-carlo-and-leapfrog-kernel.md)
- [Reflection coupling of isotropic Gaussian proposals](reflection-coupling-for-gaussian-proposals.md)

## Proof depends on

- [Free-flight comparison for exact Hamiltonian trajectories](hmc-exact-flow-free-flight-bounds.md)
- [Exact coalescence probability of reflection-coupled Gaussians](reflection-coupling-maximal-gaussian-coalescence.md) — the overlap probability of the shifted Gaussian laws, not an assertion that the Hamiltonian outputs coincide.

## Remarks

A successful momentum shift need not give identical positions under the true flow, even when $\gamma T=1$. The branchwise flow inequalities are specializations of the arXiv preprint's free-flight estimate; the probability bound is its Lemma 3.7. The numbered locators refer to that preprint rather than the refereed journal version.

## Sources

- N. Bou-Rabee, A. Eberle, and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*, Ann. Appl. Probab. 30(3) (2020), 1209–1250, [DOI:10.1214/19-AAP1528](https://doi.org/10.1214/19-AAP1528). In the [arXiv preprint](https://arxiv.org/pdf/1805.00452), see §2.3.2 and (21) (p. 8), (27)–(28) (p. 13), Lemma 3.2 and Remark 3.3 (p. 20), and Lemma 3.7, (62) (p. 22).
