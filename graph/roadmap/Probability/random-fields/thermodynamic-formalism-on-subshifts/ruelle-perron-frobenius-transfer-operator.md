# Ruelle–Perron–Frobenius transfer operator

For a continuous potential $\varphi$ on a one-sided subshift of finite type $(\Sigma_A^+, \sigma)$, the Ruelle–Perron–Frobenius transfer operator $\mathcal{L}_\varphi$ sums $e^{\varphi(y)} f(y)$ over all shift preimages $y \in \sigma^{-1}(x)$, generalizing the transfer matrix of finite-range lattice spin systems.

Let $(\Sigma_A^+, \sigma)$ be a one-sided subshift of finite type on a finite alphabet $\mathcal{A}$ with essential transition matrix $A$, and let $\varphi \in C(\Sigma_A^+, \mathbb{R})$. The **Ruelle–Perron–Frobenius transfer operator** $\mathcal{L}_\varphi : C(\Sigma_A^+) \to C(\Sigma_A^+)$ is the bounded positive linear operator defined by

$$
(\mathcal{L}_\varphi f)(x) = \sum_{y \in \sigma^{-1}(x)} e^{\varphi(y)}\,f(y) = \sum_{a \in \mathcal{A} : A_{a, x_0} = 1} e^{\varphi(a x)}\,f(a x) \qquad (x \in \Sigma_A^+),
$$

where $a x = (a, x_0, x_1, \dots) \in \Sigma_A^+$. By induction, its $n$-th iterate ($n \ge 1$) is

$$
(\mathcal{L}_\varphi^n f)(x) = \sum_{y \in \sigma^{-n}(x)} e^{S_n \varphi(y)}\,f(y), \qquad S_n \varphi(y) = \sum_{k=0}^{n-1} \varphi(\sigma^k y).
$$

It satisfies the pushforward identity and defines the dual operator $\mathcal{L}_\varphi^*$ on the space $\mathcal{M}(\Sigma_A^+)$ of finite signed Borel measures via

$$
\mathcal{L}_\varphi\bigl(f \cdot (g \circ \sigma)\bigr) = (\mathcal{L}_\varphi f) \cdot g, \qquad \int f\,d(\mathcal{L}_\varphi^* \nu) = \int (\mathcal{L}_\varphi f)\,d\nu
$$

for all $f, g \in C(\Sigma_A^+)$ and $\nu \in \mathcal{M}(\Sigma_A^+)$.

## Depends on

- [One-sided mixing subshifts of finite type and Hölder potentials](one-sided-subshift-of-finite-type-and-holder-potentials.md)

## Proof depends on

- [One-sided mixing subshifts of finite type and Hölder potentials](one-sided-subshift-of-finite-type-and-holder-potentials.md)

## Sources

- D. Ruelle, *Statistical mechanics of a one-dimensional lattice gas*, Comm. Math. Phys. 9(4) (1968), 267–278, [Springer](https://doi.org/10.1007/BF01654281).
- R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*, 2nd rev. ed., Lecture Notes in Mathematics 470, Springer (2008), Chapter 1, [Springer](https://doi.org/10.1007/978-3-540-77695-6).
- V. Baladi, *Positive Transfer Operators and Decay of Correlations*, Advanced Series in Nonlinear Dynamics 16, World Scientific (2000), Chapter 1, [World Scientific](https://doi.org/10.1142/3657).
