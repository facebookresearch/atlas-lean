# Weinberg's power-counting theorem for Feynman integrals

Weinberg's theorem: a Euclidean Feynman integral with positive masses converges absolutely if the integrand's power-counting degree is negative along every subspace of loop momenta. For a scalar graph this holds exactly when every 1PI subgraph $\gamma$ has superficial degree $D\, L(\gamma) - 2 I(\gamma) < 0$.

**Setting.** Let $D \ge 1$, $L \ge 1$ and $n \ge 1$. For each $e \in \{1, \dots, n\}$ let $c_e = (c_{e1}, \dots, c_{eL}) \in \mathbb{R}^L$, $q_e \in \mathbb{R}^D$ and $m_e > 0$, and write

$$
\ell_e(k) = \sum_{j=1}^{L} c_{ej}\, k_j + q_e, \qquad f(k) = \prod_{e=1}^{n} \frac{1}{|\ell_e(k)|^2 + m_e^2}, \qquad k = (k_1, \dots, k_L) \in (\mathbb{R}^D)^L = \mathbb{R}^{DL}.
$$

Here $q_e$ is a fixed linear combination of external momenta. For a nonzero linear subspace $S \subseteq \mathbb{R}^{DL}$, let $n(S)$ be the number of indices $e$ for which the homogeneous part $k \mapsto \sum_j c_{ej} k_j$ is not identically zero on $S$, and define the **degree of divergence along $S$**

$$
\omega(S) = \dim S - 2\, n(S).
$$

Each propagator that depends on $S$ decays like $|s|^{-2}$ as $s \to \infty$ in $S$, and the others are constant along $S$, so $\omega(S)$ is the power-counting degree of $f$ along $S$.

**Theorem (Weinberg 1960).** If $\omega(S) < 0$ for every nonzero linear subspace $S \subseteq \mathbb{R}^{DL}$, then $\int_{\mathbb{R}^{DL}} f(k)\, dk$ converges absolutely. Since $f > 0$, conversely the integral diverges if $\omega(S) \ge 0$ for some such $S$.

**Graph form.** Let $\Gamma$ be a connected Feynman graph with internal edges $1, \dots, n$, loop number $L$, positive masses $m_e$, and $\ell_e$ the edge momenta of a momentum routing, so $f = I_\Gamma$ is its Euclidean integrand. Then the hypothesis of the theorem holds if and only if

$$
\omega(\gamma) = D\, L(\gamma) - 2\, I(\gamma) < 0
$$

for every 1PI subgraph $\gamma$ of $\Gamma$ with $L(\gamma) \ge 1$, including $\Gamma$ itself if it is 1PI; here $L(\gamma)$ and $I(\gamma)$ are the loop number and the number of internal edges of $\gamma$. In that case $I_\Gamma$ is absolutely integrable over $\mathbb{R}^{DL}$ for every choice of external momenta.

## Depends on

None.

## Proof depends on

None.

## Expansion

A good breakdown separates:

- the asymptotic-coefficient calculus of functions of several variables (Weinberg's classes of functions with prescribed power behaviour along every subspace) and the induction on the dimension of the integration space that proves convergence;
- the special case of products of massive Euclidean propagators, where only the high-momentum (ultraviolet) behaviour matters;
- the reduction of the subspace condition to the subgraph condition: the worst subspaces for a graph are the loop-momentum spaces of its 1PI subgraphs, whose degrees are $D\, L(\gamma) - 2 I(\gamma)$;
- Hahn and Zimmermann's elementary proof by sector decomposition, which is the form used in the convergence proof of the forest formula.

The missing prerequisites are Feynman graph integrands with momentum routing and the asymptotic classes of functions on which Weinberg's induction runs.

## Sources

- S. Weinberg, "High-energy behavior in quantum field theory", *Physical Review* 118 (1960), 838–849. https://doi.org/10.1103/PhysRev.118.838
- Y. Hahn and W. Zimmermann, "An elementary proof of Dyson's power counting theorem", *Communications in Mathematical Physics* 10 (1968), 330–342.
- C. Itzykson and J.-B. Zuber, *Quantum Field Theory*, McGraw-Hill, 1980, Chapter 8 (power counting and Weinberg's theorem).
- J. C. Collins, *Renormalization*, Cambridge University Press, 1984 (power counting and the convergence of Feynman integrals).
