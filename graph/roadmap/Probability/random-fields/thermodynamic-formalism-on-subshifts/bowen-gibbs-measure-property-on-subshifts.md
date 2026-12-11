# Bowen's Gibbs property for Ruelle equilibrium measures

For a Hölder potential $\varphi$ on a mixing subshift of finite type, the Ruelle–Perron–Frobenius invariant probability measure $\mu_\varphi = h\nu$ is the unique shift-invariant measure whose cylinder probabilities are uniformly comparable to $\exp(S_n \varphi(x) - n P(\varphi))$.

Let $(\Sigma_A^+, \sigma)$ be a topologically mixing one-sided SFT, let $\varphi \in \mathcal{F}_\theta(\Sigma_A^+, \mathbb{R})$, and let $(\lambda, h, \nu)$ be the Ruelle–Perron–Frobenius eigen-triple with $\mu_\varphi = h\nu$ and $P = \ln \lambda$.

**Bowen–Gibbs bounds.** There exists a constant $C \ge 1$ (depending only on $\Sigma_A^+$, $\theta$, and $\varphi$) such that for every integer $n \ge 1$, every admissible word $(a_0, \dots, a_{n-1})$, and every point $x$ in the cylinder $[a_0 \dots a_{n-1}]$,

$$
C^{-1} \le \frac{\mu_\varphi([a_0 \dots a_{n-1}])}{\exp\bigl(S_n \varphi(x) - n P\bigr)} \le C.
$$

**Uniqueness and ergodicity.** The measure $\mu_\varphi$ is ergodic, and if $\mu'$ is any $\sigma$-invariant Borel probability measure on $\Sigma_A^+$ satisfying the Bowen–Gibbs inequalities for some constants $C' \ge 1$ and $P' \in \mathbb{R}$, then necessarily $P' = P = \ln \lambda$ and $\mu' = \mu_\varphi$.

**Cohomology criterion.** Two Hölder potentials $\varphi, \psi \in \mathcal{F}_\theta(\Sigma_A^+, \mathbb{R})$ generate the same Gibbs measure $\mu_\varphi = \mu_\psi$ if and only if they are cohomologous up to a constant: there exist $u \in \mathcal{F}_\theta(\Sigma_A^+, \mathbb{R})$ and $c \in \mathbb{R}$ such that $\varphi - \psi = u \circ \sigma - u + c$.

## Depends on

- [Ruelle–Perron–Frobenius theorem on mixing subshifts of finite type](ruelle-perron-frobenius-theorem.md)

## Proof depends on

- [Ruelle–Perron–Frobenius theorem on mixing subshifts of finite type](ruelle-perron-frobenius-theorem.md)

## Sources

- R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*, 2nd rev. ed., Lecture Notes in Mathematics 470, Springer (2008), Chapter 1, [Springer](https://doi.org/10.1007/978-3-540-77695-6).
- D. Ruelle, *Thermodynamic Formalism*, 2nd ed., Cambridge University Press (2004), Chapter 5, [Cambridge University Press](https://doi.org/10.1017/CBO9780511617546).
