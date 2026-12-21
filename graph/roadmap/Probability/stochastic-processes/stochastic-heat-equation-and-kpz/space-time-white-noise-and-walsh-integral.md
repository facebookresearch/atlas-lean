# Space-time white noise

Let $(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space with a complete, right-continuous filtration $(\mathcal{F}_t)_{t \ge 0}$. Write $D = [0, \infty) \times \mathbb{R}$ and let $|A|$ denote the Lebesgue area of a Borel set $A \subseteq D$.

Suppose $\xi$ assigns a real-valued function $\xi(A)$ on $\Omega$ to each finite-area Borel set $A \subseteq D$, including sets of area zero. Then $\xi$ is **Gaussian space-time white noise** if and only if the following conditions hold:

1. **Isonormal Gaussian family.** There is a single real linear isometry $W : L^2(D, dt\,dx) \to L^2(\Omega, \mathcal{F}, \mathbb{P})$ whose values are jointly Gaussian, with $\mathbb{E}[W(f)] = 0$ for every $f \in L^2(D, dt\,dx)$. For each such set $A$, $\xi(A) = W(\mathbf{1}_A)$ almost surely, where $\mathbf{1}_A$ is the indicator of $A$. In this normalization, $\mathbb{E}[\xi(A)\xi(B)] = |A \cap B|$ for all finite-area Borel sets $A, B \subseteq D$.
2. **Past and future.** For every $t \ge 0$ and every such $A$, $\xi(A)$ is $\mathcal{F}_t$-measurable if $A \subseteq [0,t] \times \mathbb{R}$, and independent of $\mathcal{F}_t$ if $A \subseteq (t,\infty) \times \mathbb{R}$.
3. **Martingales and orthogonality.** For each Borel set $s \subseteq \mathbb{R}$ of finite Lebesgue length, the process $M_t(s) = \xi([0,t] \times s)$, $t \ge 0$, is a martingale with respect to $(\mathcal{F}_t)$. For any two disjoint such sets $s$ and $u$, the product process $t \mapsto M_t(s)M_t(u)$ is also a martingale with respect to this filtration.

## Sources

- J. B. Walsh, *An introduction to stochastic partial differential equations*, in *École d'Été de Probabilités de Saint-Flour XIV—1984*, Lecture Notes in Math. 1180, Springer (1986), 265–439, [Springer](https://doi.org/10.1007/BFb0074920), Chapter 1 (not read; unverified).
- D. Khoshnevisan, *Analysis of Stochastic Partial Differential Equations*, CBMS Regional Conference Series in Mathematics 119, American Mathematical Society (2014), [AMS](https://doi.org/10.1090/cbms/119), Chapter 3, Section 3.1 (not read; unverified).
