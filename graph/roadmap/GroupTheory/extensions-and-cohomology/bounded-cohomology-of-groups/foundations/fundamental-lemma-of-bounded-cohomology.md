# Fundamental lemma of homological algebra for bounded cohomology

Any bounded $\Gamma$-morphism extends uniquely up to $\Gamma$-homotopy from a strong resolution to a relatively injective complex, so every relatively injective strong resolution computes $H^\bullet_b(\Gamma, V)$ up to canonical topological isomorphism.

**Theorem (Ivanov, 1985; Burger–Monod, 2002).** Let $\Gamma$ be a discrete group, let $V, W$ be normed $\mathbb{R}[\Gamma]$-modules, let $0 \to V \to V^\bullet$ be a strong resolution of $V$, and let $0 \to W \to W^\bullet$ be an augmented complex of normed $\mathbb{R}[\Gamma]$-modules in which every $W^n$ ($n \ge 0$) is relatively injective.

1. Every bounded $\Gamma$-morphism $\alpha \colon V \to W$ extends to a bounded $\Gamma$-chain map $\alpha^\bullet \colon V^\bullet \to W^\bullet$, and any two such extensions are boundedly $\Gamma$-homotopic.
2. In particular, if $0 \to V \to V^\bullet$ is any relatively injective strong resolution of $V$, then there is a canonical bi-Lipschitz isomorphism in every degree $n \ge 0$,

    $$
    H^n\bigl((V^\bullet)^\Gamma\bigr) \cong H^n_b(\Gamma, V).
    $$

3. Moreover, the canonical seminorm on $H^n_b(\Gamma, V)$ computed from the standard homogeneous resolution $C^\bullet_b(\Gamma, V)$ is minimal: for every strong resolution $V^\bullet$ of $V$, there exists a $\Gamma$-chain map $V^\bullet \to C^\bullet_b(\Gamma, V)$ extending $\mathrm{id}_V$ of norm at most $1$ in every degree.

**Proof outline.** For (1), construct $\alpha^n \colon V^n \to W^n$ inductively: using the contracting homotopy $k^\bullet$ of $V^\bullet$, the map $\delta^{n-1} \colon V^{n-1} / \ker(\delta^{n-1}) \to V^n$ is strongly injective with left inverse induced by $k^n$, so relative injectivity of $W^n$ extends $\alpha^{n-1}$ along $\delta^{n-1}$. Uniqueness up to bounded $\Gamma$-homotopy follows by applying the same inductive extension to the difference $\alpha^\bullet - \beta^\bullet$. Part (2) follows by comparing $V^\bullet$ with the standard resolution $C^\bullet_b(\Gamma, V)$ (which is a relatively injective strong resolution of $V$). For (3), define $\tau^n \colon V^n \to C^n_b(\Gamma, V)$ inductively by $\tau^0(v)(g_0) = g_0 \cdot k^0(g_0^{-1} \cdot v)$ and

$$
\tau^n(v)(g_0, \dots, g_n) = \tau^{n-1}\bigl(g_0 \cdot k^n(g_0^{-1} \cdot v)\bigr)(g_1, \dots, g_n),
$$

which satisfies $\|\tau^n\| \le 1$ by induction.

## Depends on

- [Bounded cohomology of a discrete group](bounded-cohomology-of-a-group.md)
- [Relatively injective normed group module and strong resolution](relatively-injective-normed-g-module.md)

## Proof depends on

- [Homogeneous bounded bar cochain complex](homogeneous-bounded-bar-complex.md)
- [Relatively injective normed group module and strong resolution](relatively-injective-normed-g-module.md)

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 4, Theorem 4.14, Corollary 4.15, Theorem 4.16, and Corollary 4.17.
- Nikolai V. Ivanov, *Foundations of the theory of bounded cohomology*, J. Soviet Math. 37 (1987), 1090–1115 (Russian original: Zap. Nauchn. Sem. LOMI 143, 1985), [DOI 10.1007/BF01086634](https://doi.org/10.1007/BF01086634), Section 3.
