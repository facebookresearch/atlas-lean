# Squared-distance contraction under synchronous exact HMC

Let $d\ge1$ be an integer and let $U\in C^4(\mathbb R^d;\mathbb R)$ have a local minimum at $0$ with $U(0)=0$ and globally bounded second, third, and fourth derivatives. Let $L=\sup_{x\in\mathbb R^d}\|\nabla^2U(x)\|_{\mathrm{op}}$. Suppose $K>0$ and $\mathcal R\ge0$ satisfy $\langle x-y,\nabla U(x)-\nabla U(y)\rangle\ge K\|x-y\|^2$ whenever $\|x-y\|\ge\mathcal R$, where $\|\cdot\|$ denotes the Euclidean norm. In particular $0<K\le L$.

Let $q_t(x,v)$ be the position at time $t$ of the exact Hamiltonian flow $\dot q=p$, $\dot p=-\nabla U(q)$, with initial position $x$ and velocity $v$. For every $t>0$ with $Lt^2<K/L$, every $x,y$ with $\|x-y\|\ge2\mathcal R$, and every $v\in\mathbb R^d$,

$$
\|q_t(x,v)-q_t(y,v)\|^2\le\left(1-\frac{Kt^2}{2}\right)\|x-y\|^2.
$$

The same inequality at $Lt^2=K/L$ follows by continuity in $t$ from below. There is no restriction on the common velocity in the exact flow.

## Depends on

- [Hamiltonian Monte Carlo and the leapfrog transition kernel](hamiltonian-monte-carlo-and-leapfrog-kernel.md)

## Proof depends on

- [Free-flight comparison for exact Hamiltonian trajectories](hmc-exact-flow-free-flight-bounds.md) — the equal-velocity comparison used to control the trajectory difference and keep it in the region where the gradient inequality applies.

## Remarks

The displayed estimate is for the squared distance. The numbered locators refer to the arXiv preprint rather than the refereed journal version.

## Sources

- N. Bou-Rabee, A. Eberle, and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*, Ann. Appl. Probab. 30(3) (2020), 1209–1250, [DOI:10.1214/19-AAP1528](https://doi.org/10.1214/19-AAP1528). In the [arXiv preprint](https://arxiv.org/pdf/1805.00452), see Assumption 2.1 (p. 6), Lemma 3.4 and Remark 3.5 (p. 21), and the squared-distance and separation estimates completing its proof (p. 27).
