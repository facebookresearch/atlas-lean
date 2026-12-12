# Generalized Wigner matrices and stochastic domination

A **generalized Wigner matrix** is a Hermitian random matrix whose independent centered upper-triangular entries follow a doubly stochastic variance profile $s_{ij} \asymp N^{-1}$, paired with the **stochastic domination** notation $X \prec Y$ and overwhelming-probability events.

Fix an integer $N \ge 1$ and symmetry parameter $\beta \in \{1, 2\}$. A **generalized Wigner matrix** $H = (h_{ij})_{1 \le i, j \le N}$ is a real symmetric ($\beta = 1$) or complex Hermitian ($\beta = 2$) random matrix whose upper-triangular entries $\{h_{ij} : 1 \le i \le j \le N\}$ are independent centered random variables with variances $s_{ij} := \mathbb{E}[|h_{ij}|^2]$ satisfying:

1. **Doubly stochastic variance profile:** for every $1 \le i \le N$, $\sum_{j=1}^N s_{ij} = 1$, and there exist $N$-independent constants $0 < c_1 \le C_1 < \infty$ such that $c_1 N^{-1} \le s_{ij} \le C_1 N^{-1}$ for all $1 \le i, j \le N$.
2. **Uniform moment (or subexponential) bounds:** for every integer $p \ge 1$ there exists a constant $C_p < \infty$, independent of $N$, such that $\mathbb{E}\bigl[|\sqrt{N}\, h_{ij}|^p\bigr] \le C_p$ for all $1 \le i, j \le N$ (the subexponential class further requires $\mathbb{P}(|\sqrt{N}\, h_{ij}| > t) \le C e^{-c t^\alpha}$ for constants $C, c, \alpha > 0$).

In the complex Hermitian case ($\beta = 2$), dynamical universality results additionally impose a non-degeneracy condition on the real and imaginary parts, such as $\operatorname{Var}(\operatorname{Re} h_{ij}) \asymp \operatorname{Var}(\operatorname{Im} h_{ij})$ with either independent real/imaginary parts or isotropic entry law (Bourgade–Erdős–Yau–Yin, Definition 2.1), or a uniform lower bound on the $2 \times 2$ real-imaginary covariance matrix (Bourgade–Yau, Definition 1.1).

For two families of complex (or nonnegative) random variables $X = (X^{(N)}(u))_{u \in U^{(N)}}$ and nonnegative $Y = (Y^{(N)}(u))_{u \in U^{(N)}}$ indexed by $N \ge 1$ and parameter sets $U^{(N)}$, $X$ is **stochastically dominated** by $Y$, written $X \prec Y$ (uniformly in $u \in U^{(N)}$), if for every $\varepsilon > 0$ and every $D > 0$ there exists $N_0(\varepsilon, D)$ such that for all $N \ge N_0(\varepsilon, D)$,

$$
\sup_{u \in U^{(N)}} \mathbb{P}\Bigl(|X^{(N)}(u)| > N^{\varepsilon}\, Y^{(N)}(u)\Bigr) \le N^{-D}.
$$

A family of events $(\Xi^{(N)})_{N \ge 1}$ holds with **overwhelming probability** (or **very high probability**) if for every $D > 0$ there exists $N_0(D)$ such that $\mathbb{P}(\Xi^{(N)}) \ge 1 - N^{-D}$ for all $N \ge N_0(D)$.

## Depends on

- [Normalised real Wigner matrix](../wigner-matrix-real.md)

## Proof depends on

- [Normalised real Wigner matrix](../wigner-matrix-real.md)

## Sources

- L. Erdős, H.-T. Yau, and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*, Adv. Math. 229 (2012), no. 3, 1435–1515, [DOI](https://doi.org/10.1016/j.aim.2011.12.010), Section 2.1, equations (2.1)–(2.5).
- L. Erdős, A. Knowles, H.-T. Yau, and J. Yin, *The local semicircle law for a general class of random matrices*, Electron. J. Probab. 18 (2013), no. 59, 1–58, [DOI](https://doi.org/10.1214/EJP.v18-2473), Section 2, Definition 2.1.
- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 2, Definition 2.1.
- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6), Section 1, Definition 1.1.
