# Free uniform bulk deviation at $q = 2$

Fix $d,N\in\mathbb N$. Write $E_n$ for the set of nearest-neighbour edges of the box $\Lambda_n=\{-n,\ldots,n\}^d$. For $t\in\mathbb R$, put $p=\sigma(t)=e^t/(1+e^t)$, the [logistic function](../convexity-of-the-free-energy-and-edge-densities/fsc-logistic.md) at $t$. Let $\phi_n$ be the free [random-cluster probability](../random-cluster-measures-on-finite-graphs/fk-prob.md) on $\Lambda_n$ at $(p,2)$. For a box edge $e'$, let $\theta^0_{e'}(p)$ be its [free edge density](free-edge-density.md), the probability that the corresponding edge in $\mathbb Z^d$ is open under the chosen infinite-volume free measure at $(p,2)$.

Free uniform bulk deviation means that for every $e'\in E_N$ and every real $t$ there are sets $I_n\subseteq E_n$ and nonnegative real numbers $\delta_n$ for $n\in\mathbb N$ such that

$$
\left|\phi_n(e\text{ open})-\theta^0_{e'}(p)\right|\leq\delta_n
\qquad\text{for every }n\text{ and every }e\in I_n,
$$

and, as $n\to\infty$,

$$
\delta_n\to 0,\qquad \frac{|E_n|-|I_n|}{|E_n|}\to 0.
$$

The fraction is zero when $E_n$ is empty. If $d=0$ or $N=0$, there is no reference edge in $E_N$, so the condition holds vacuously.
