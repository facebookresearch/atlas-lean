# General-state Cheeger inequality for reversible Markov kernels

The Lawler–Sokal generalization of Cheeger's inequality sandwiches the $L^2(\pi)$ spectral gap $\gamma$ of any reversible Markov kernel on a general probability space between $k^2 / 8$ and $k$ in terms of its product-normalized conductance $k$.

Let $(\mathcal{X}, \mathcal{B}, \pi)$ be a probability space and let $P$ be a Markov transition kernel reversible with respect to $\pi$. Let $\mathcal{E}(f, f) = \frac{1}{2} \iint (f(x) - f(y))^2 \, \pi(dx) P(x, dy)$ be its Dirichlet form on $L^2(\pi)$, let $\gamma = \inf\{\mathcal{E}(f, f) / \operatorname{Var}_\pi(f) : f \in L^2(\pi), \, \operatorname{Var}_\pi(f) > 0\}$ be the right spectral gap of $I - P$, and define the **Lawler–Sokal conductance** $k$ by

$$
k := \inf \left\{ \frac{\int_A P(x, A^c) \, \pi(dx)}{\pi(A)\pi(A^c)} : A \in \mathcal{B}, \; 0 < \pi(A) < 1 \right\}.
$$

Here $L^2(\pi)$ consists of square-integrable real-valued functions modulo equality almost everywhere.
Both infima are taken in $[0,+\infty]$, with $\inf\varnothing = +\infty$.
On a one-point space, for example, both families are empty.

With these conventions, every such kernel satisfies

$$
\frac{k^2}{8} \le \gamma \le k.
$$

## Sources

- G. F. Lawler and A. D. Sokal, *Bounds on the $L^2$ spectrum for Markov chains and Markov processes: a generalization of Cheeger's inequality*, Transactions of the American Mathematical Society 309(2) (1988), 557–580, Theorem 2.1, [DOI:10.1090/S0002-9947-1988-0930082-9](https://doi.org/10.1090/S0002-9947-1988-0930082-9).
