# Vanishing of bounded cohomology for amenable groups

If $\Gamma$ is an amenable discrete group and $V = E'$ is any dual normed $\mathbb{R}[\Gamma]$-module, then $H^n_b(\Gamma, V) = 0$ for every integer $n \ge 1$.

**Theorem (Trauber; Johnson, 1972; Gromov, 1982).** Let $\Gamma$ be an amenable discrete group (admitting a left-invariant mean $m \colon \ell^\infty(\Gamma, \mathbb{R}) \to \mathbb{R}$), and let $V = E'$ be any dual normed $\mathbb{R}[\Gamma]$-module (in particular $V = \mathbb{R}$ with the trivial action). Then

$$
H^n_b(\Gamma, V) = 0 \qquad \text{for all } n \ge 1.
$$

**Proof outline.** Given $f \in C^n_b(\Gamma, E')^\Gamma$ ($n \ge 1$), define $T^n(f) \in C^{n-1}_b(\Gamma, E')$ by applying the left-invariant mean $m$ to the bounded function $x \mapsto (f(x, g_0, \dots, g_{n-1}))(e)$ for each $e \in E$:

$$
\bigl(T^n(f)(g_0, \dots, g_{n-1})\bigr)(e) = m\bigl(x \mapsto f(x, g_0, \dots, g_{n-1})(e)\bigr).
$$

Boundedness of $m$ ($\|m\| = 1$) implies $\|T^n(f)\|_\infty \le \|f\|_\infty$, and left-invariance of $m$ together with $\Gamma$-invariance of $f$ implies that $T^n(f)$ is $\Gamma$-invariant:

$$
(g \cdot T^n(f))(g_0, \dots, g_{n-1})(e) = m\bigl(x \mapsto f(g x, g_0, \dots, g_{n-1})(e)\bigr) = T^n(f)(g_0, \dots, g_{n-1})(e).
$$

By linearity of $m$, $(\delta^{n-1} T^n + T^{n+1} \delta^n)(f) = f$ for every $f \in C^n_b(\Gamma, E')^\Gamma$ with $n \ge 1$. Thus $T^\bullet$ is a bounded contracting homotopy on $C^{\ge 1}_b(\Gamma, E')^\Gamma$, whence $H^n_b(\Gamma, E') = 0$ for all $n \ge 1$.

## Depends on

- [Normed and dual group modules](normed-and-dual-group-modules.md)
- [Bounded cohomology of a discrete group](bounded-cohomology-of-a-group.md)
- [Left-invariant mean on a group](../../../../Geometry/geometric-group-theory/amenable-groups/left-invariant-mean.md)

## Proof depends on

- [Homogeneous bounded bar cochain complex](homogeneous-bounded-bar-complex.md)
- [Bounded cohomology of a discrete group](bounded-cohomology-of-a-group.md)
- [Left-invariant mean on a group](../../../../Geometry/geometric-group-theory/amenable-groups/left-invariant-mean.md)

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 3, Theorem 3.6 and Corollary 3.7.
- Barry E. Johnson, *Cohomology in Banach Algebras*, Memoirs of the American Mathematical Society, no. 127, AMS (1972), [DOI 10.1090/memo/0127](https://doi.org/10.1090/memo/0127), Section 2.
