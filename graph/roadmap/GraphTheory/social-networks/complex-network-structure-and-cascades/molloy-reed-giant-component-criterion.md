# Molloy–Reed giant-component criterion

Let $\mathrm{CM}_n(\mathbf{d}^{(n)})$ be a sequence of undirected configuration models whose empirical degree distributions converge to $(p_k)_{k \ge 0}$ with finite positive mean $\langle k \rangle$, convergent mean degree, and $p_2 < 1$. Then a unique giant component of linear order $\Theta(n)$ exists asymptotically almost surely when $Q = \sum_{k=0}^\infty k(k - 2) p_k > 0$ and fails to exist when $Q < 0$.

## Statement

For each $n \ge 1$, let $\mathbf{d}^{(n)} = (d_1^{(n)}, \dots, d_n^{(n)})$ have even sum $L_n = \sum_{i=1}^n d_i^{(n)}$ and empirical degree fractions $p_k^{(n)} = n^{-1} |\{i : d_i^{(n)} = k\}|$. Assume:

- $p_k^{(n)} \to p_k$ as $n \to \infty$ for every $k \ge 0$, where $(p_k)$ is a probability distribution with $\langle k \rangle = \sum_{k=1}^\infty k p_k \in (0, \infty)$ and $p_2 < 1$;
- $L_n / n \to \langle k \rangle$ as $n \to \infty$ (uniform integrability of the degree distribution);
- if $p_1 = 0$, then $\sum_{i=1}^n (d_i^{(n)})^2 = O(n)$.

Define the **Molloy–Reed parameter**

$$
Q = \sum_{k=0}^\infty k(k - 2) p_k \in [-1, \infty],
$$

so that $Q > 0$ holds if and only if $\langle k^2 \rangle > 2\langle k \rangle$ (including the case $\langle k^2 \rangle = \infty$). Let $|\mathcal{C}_1| \ge |\mathcal{C}_2|$ denote the sizes of the two largest connected components of $\mathrm{CM}_n(\mathbf{d}^{(n)})$.

1. (**Subcritical regime.**) If $Q < 0$, then $|\mathcal{C}_1| / n \xrightarrow{\mathbb{P}} 0$ as $n \to \infty$. (The critical case $Q = 0$ is not covered by $p_2 < 1$ alone: for instance, $p_0 = p_2 = 1/2$ satisfies $Q = 0$ and $p_2 < 1$, yet the degree-$2$ vertices form a random $2$-regular configuration model whose largest cycle has size $\Theta(n)$ with positive limiting probability.)
2. (**Supercritical regime.**) If $Q > 0$, then the excess-degree generating function equation $u = G_1(u)$ has a unique root $u \in [0, 1)$ (with $u \in (0, 1)$ if $p_1 > 0$ and $u = 0$ if $p_1 = 0$), and as $n \to \infty$,

    $$
    \frac{|\mathcal{C}_1|}{n} \xrightarrow{\mathbb{P}} S = 1 - G_0(u) > 0, \qquad \frac{|\mathcal{C}_2|}{n} \xrightarrow{\mathbb{P}} 0.
    $$

Under the additional finite-second-moment condition $\frac{1}{n} \sum (d_i^{(n)})^2 \to \langle k^2 \rangle < \infty$, the same convergence holds conditioned on $\mathrm{CM}_n(\mathbf{d}^{(n)})$ being simple.

## Proof idea

Expose components of $\mathrm{CM}_n(\mathbf{d}^{(n)})$ sequentially by breadth-first exploration of half-edges. Locally around a uniformly random vertex, the explored neighborhood couples to a two-stage Galton–Watson branching process whose root has offspring law $(p_k)$ and every subsequent generation has offspring law $(q_k)$ with mean $G_1'(1^-) = 1 + Q / \langle k \rangle$. By the Galton–Watson extinction criterion, survival probability $S = 1 - G_0(u)$ is positive if and only if $G_1'(1^-) > 1$, i.e., $Q > 0$. Tracking the death process of unpaired half-edges via fluid-limit differential equations (Janson and Luczak) proves concentration of $|\mathcal{C}_1|/n$ around $S$ and shows all remaining components have sublinear size $o_p(n)$.

## Depends on

- [Undirected configuration model](undirected-configuration-model.md)
- [Excess degree distribution and generating functions](excess-degree-distribution.md)

## Proof depends on

- [Undirected configuration model](undirected-configuration-model.md)
- [Excess degree distribution and generating functions](excess-degree-distribution.md)
- [Galton–Watson extinction criterion](../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)
- [Extinction probability is the least fixed point](../../../Probability/branching-processes/galton-watson-process/is-least-extinction-prob.md)

## Sources

- M. Molloy and B. Reed, ["A critical point for random graphs with a given degree sequence"](https://doi.org/10.1002/rsa.3240060204), *Random Structures & Algorithms* 6 (1995), no. 2–3, 161–179, Theorem 1.
- M. Molloy and B. Reed, ["The size of the giant component of a random graph with a given degree sequence"](https://doi.org/10.1017/S0963548398003526), *Combinatorics, Probability and Computing* 7 (1998), no. 3, 295–305, Theorem 1.
- S. Janson and M. J. Luczak, ["A new approach to the giant component problem"](https://doi.org/10.1002/rsa.20231), *Random Structures & Algorithms* 34 (2009), no. 2, 197–216, Theorem 2.3 and Remark 2.7.
