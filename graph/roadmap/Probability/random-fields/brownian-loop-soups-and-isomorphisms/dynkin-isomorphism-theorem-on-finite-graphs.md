# Dynkin's isomorphism theorem on finite weighted graphs

For a continuous-time symmetric random walk killed at the boundary of a finite weighted graph, adding its occupation-time field along the Doob $h$-transform bridge from $a$ to $b$ to half the squared independent discrete GFF equals tilting half the squared GFF by $h(a) h(b)$.

Let $G = (V, E)$ be a finite connected simple graph with symmetric positive conductances $c_{xy} = c_{yx} > 0$ on edges $\{x, y\} \in E$, nonempty boundary $\partial V \subsetneq V$, and interior $V_0 = V \setminus \partial V$. Let $(X_t)_{t \ge 0}$ be the continuous-time reversible Markov chain on $V$ jumping from $x$ to $y \sim x$ at rate $c_{xy}$ (with generator $(\Delta_G f)(x) = \sum_{y \sim x} c_{xy}(f(y) - f(x))$), killed at $H_{\partial V} := \inf\{t \ge 0 : X_t \in \partial V\}$. Let $G_{V_0}(x, y) := (-\Delta_G|_{V_0})^{-1}(x, y)$ be the discrete Dirichlet Green's function, and let $h = (h(x))_{x \in V_0}$ be an independent zero-boundary discrete Gaussian free field on $G$ with covariance $G_{V_0}$.

For any $a, b \in V_0$ with $G_{V_0}(a, b) > 0$, let $\mathbb{P}_{a \to b}$ denote the normalized probability law of the **Doob $G_{V_0}(\cdot, b)$-transform** of the killed Markov chain started at $a$ and terminated at its last visit to $b$ (with jump rates $q^{b}(x, y) = c_{xy} G_{V_0}(y, b) / G_{V_0}(x, b)$ for all $x, y \in V_0$ with $y \sim x$, including $x = b$, together with killing at $b$ at rate $1/G_{V_0}(b, b)$), and write $L = (L_x)_{x \in V_0}$ for its total occupation-time field $L_x := \int_0^{\zeta} \mathbf{1}_{\{X_t = x\}}\,dt$ up to its lifetime $\zeta$. Then for every bounded measurable function $F : \mathbb{R}^{V_0} \to \mathbb{R}$,

$$
\mathbb{E}\!\left[h(a) h(b)\, F\!\left(\tfrac{1}{2} h^2\right)\right] = G_{V_0}(a, b)\, \mathbb{E}_{a \to b}\!\left[F\!\left(\tfrac{1}{2} h^2 + L\right)\right],
$$

where $\frac{1}{2} h^2 := (\frac{1}{2} h(x)^2)_{x \in V_0}$ and $h$ is independent of $L$ under $\mathbb{E}_{a \to b}$.

## Depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](../gaussian-free-field/discrete-gaussian-free-field.md)
- [Green-function covariance of the discrete GFF](../gaussian-free-field/dgff-green-function-covariance.md)

## Proof depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](../gaussian-free-field/discrete-gaussian-free-field.md)
- [Green-function covariance of the discrete GFF](../gaussian-free-field/dgff-green-function-covariance.md)

## Sources

- E. B. Dynkin, *Gaussian and non-Gaussian random fields associated with Markov processes*, J. Funct. Anal. 55 (1984), 344–376, [ScienceDirect](https://doi.org/10.1016/0022-1236(84)90004-1), Theorem 1.1.
- M. B. Marcus and J. Rosen, *Markov Processes, Gaussian Processes, and Local Times*, Cambridge Studies in Advanced Mathematics 100, Cambridge Univ. Press (2006), [Cambridge University Press](https://doi.org/10.1017/CBO9780511617997), Theorem 8.1.3.
- A.-S. Sznitman, *Topics in Occupation Times and Gaussian Free Fields*, Zurich Lectures in Advanced Mathematics, European Mathematical Society (2012), [EMS Press](https://doi.org/10.4171/109), Chapter 2.
