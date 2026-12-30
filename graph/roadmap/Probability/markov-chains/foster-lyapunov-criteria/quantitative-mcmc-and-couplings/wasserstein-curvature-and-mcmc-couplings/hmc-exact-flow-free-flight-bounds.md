# Free-flight comparison for exact Hamiltonian trajectories

Let $d\ge1$ be an integer and let $U\in C^1(\mathbb R^d;\mathbb R)$ have globally $L$-Lipschitz gradient for some $L\ge0$. Write $(q_s(x,u),p_s(x,u))$ for the exact solution of $\dot q=p$, $\dot p=-\nabla U(q)$ with initial data $(x,u)$. Use the Euclidean norm throughout.

For any $x,y,u,v\in\mathbb R^d$ and any $t\ge0$ with $Lt^2\le1$, set $z=x-y$, $w=u-v$, and $B=\max\{\|z\|,\|z+tw\|\}$. Then

$$
\sup_{0\le s\le t}\|q_s(x,u)-q_s(y,v)-z-sw\|\le Lt^2B,
$$

and

$$
\sup_{0\le s\le t}\|p_s(x,u)-p_s(y,v)-w\|
\le Lt\sup_{0\le s\le t}\|q_s(x,u)-q_s(y,v)\|
\le Lt(1+Lt^2)B.
$$

Indeed, the norm of the free-flight separation $z+sw$ is at most $B$ on the entire interval. Subtracting the position integral equations and applying the Lipschitz bound gives $A\le (Lt^2/2)(A+B)$, where $A$ is the position error supremum in the first inequality. The momentum integral equation yields the second estimate.

## Depends on

- [Hamiltonian Monte Carlo and the leapfrog transition kernel](hamiltonian-monte-carlo-and-leapfrog-kernel.md)

## Proof depends on

- [Hamiltonian Monte Carlo and the leapfrog transition kernel](hamiltonian-monte-carlo-and-leapfrog-kernel.md) — exact Hamiltonian equations, integrated once for momentum and twice for position.

## Remarks

This is the exact-flow case of Lemma 3.2 in the arXiv preprint. Its proof uses the Lipschitz bound on the gradient, not the higher derivative bounds imposed elsewhere in the paper. The numbered locators refer to the preprint rather than the refereed journal version.

## Sources

- N. Bou-Rabee, A. Eberle, and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*, Ann. Appl. Probab. 30(3) (2020), 1209–1250, [DOI:10.1214/19-AAP1528](https://doi.org/10.1214/19-AAP1528). In the [arXiv preprint](https://arxiv.org/pdf/1805.00452), see Lemma 3.2 and (46), (51)–(52) (p. 20), and the proof of Lemma 3.2 (p. 23).
