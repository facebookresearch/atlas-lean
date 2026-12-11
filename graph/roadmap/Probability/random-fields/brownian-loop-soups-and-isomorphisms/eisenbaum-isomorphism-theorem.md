# Eisenbaum's unconditioned isomorphism theorem

Eisenbaum's isomorphism relates the unconditioned occupation-time field of a killed symmetric random walk started at $a$ to a shifted discrete Gaussian free field without conditioning on the terminal point.

Let $G = (V, E, c)$ be a finite connected weighted graph with nonempty boundary $\partial V \subsetneq V$, interior $V_0 = V \setminus \partial V$, continuous-time killed random walk $(X_t)_{0 \le t < H_{\partial V}}$ with occupation-time field $L = (L_x)_{x \in V_0}$, and an independent zero-boundary discrete Gaussian free field $h = (h(x))_{x \in V_0}$ with covariance $G_{V_0} = (-\Delta_G|_{V_0})^{-1}$.

For every starting vertex $a \in V_0$, every nonzero real shift $s \in \mathbb{R} \setminus \{0\}$, and every bounded measurable function $F : \mathbb{R}^{V_0} \to \mathbb{R}$,

$$
\mathbb{E}_a\!\left[F\!\left(L + \frac{1}{2}(h + s)^2\right)\right] = \mathbb{E}\!\left[\left(1 + \frac{h(a)}{s}\right) F\!\left(\frac{1}{2}(h + s)^2\right)\right],
$$

where $(h + s)^2 := ((h(x) + s)^2)_{x \in V_0}$ and $h$ is independent of $L$ under $\mathbb{E}_a$. Equivalently, for every $\lambda \in [0, \infty)^{V_0}$,

$$
\mathbb{E}_a\!\left[\exp\bigl(-\langle \lambda, L \rangle\bigr)\, \exp\!\left(-\frac{1}{2}\langle \lambda, (h + s)^2 \rangle\right)\right] = \mathbb{E}\!\left[\left(1 + \frac{h(a)}{s}\right) \exp\!\left(-\frac{1}{2}\langle \lambda, (h + s)^2 \rangle\right)\right].
$$

## Depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](../gaussian-free-field/discrete-gaussian-free-field.md)
- [Green-function covariance of the discrete GFF](../gaussian-free-field/dgff-green-function-covariance.md)

## Proof depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](../gaussian-free-field/discrete-gaussian-free-field.md)
- [Dynkin's isomorphism theorem on finite weighted graphs](dynkin-isomorphism-theorem-on-finite-graphs.md)
- [Green-function covariance of the discrete GFF](../gaussian-free-field/dgff-green-function-covariance.md)

## Sources

- N. Eisenbaum, *Une version sans conditionnement du théorème d'isomorphisme de Dynkin*, in *Séminaire de Probabilités XXIX*, Lecture Notes in Math. 1613, Springer (1995), 266–289, [Springer](https://doi.org/10.1007/BFb0094218), Theorem 1.1.
- M. B. Marcus and J. Rosen, *Markov Processes, Gaussian Processes, and Local Times*, Cambridge Univ. Press (2006), [Cambridge University Press](https://doi.org/10.1017/CBO9780511617997), Theorem 8.1.1.
- A.-S. Sznitman, *Topics in Occupation Times and Gaussian Free Fields*, Zurich Lectures in Advanced Mathematics, European Mathematical Society (2012), [EMS Press](https://doi.org/10.4171/109), Chapter 2.
