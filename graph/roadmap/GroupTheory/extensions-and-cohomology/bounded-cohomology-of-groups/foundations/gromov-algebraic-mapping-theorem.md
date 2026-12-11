# Gromov's algebraic mapping theorem for bounded cohomology

If $\varphi \colon \Gamma_1 \to \Gamma_2$ is a surjective group homomorphism with amenable kernel $K$, then the induced pullback $\varphi^* \colon H^n_b(\Gamma_2, V) \to H^n_b(\Gamma_1, V)$ is an isometric isomorphism in every degree $n \ge 0$ for every dual $\Gamma_2$-module $V$.

**Theorem (Gromov, 1982; Ivanov, 1985).** Let $\varphi \colon \Gamma_1 \to \Gamma_2$ be a surjective homomorphism of discrete groups whose kernel $K = \ker(\varphi)$ is amenable, and let $V = E'$ be any dual normed $\mathbb{R}[\Gamma_2]$-module (in particular $V = \mathbb{R}$ with the trivial action), viewed as a $\Gamma_1$-module via $\varphi$. Then for every integer $n \ge 0$, the pullback homomorphism

$$
\varphi^* \colon H^n_b(\Gamma_2, V) \longrightarrow H^n_b(\Gamma_1, V)
$$

is an isometric isomorphism.

**Proof outline.** Let $m$ be a left-invariant mean on the amenable group $K$. For each $n \ge 0$, the space $C^n_b(\Gamma_2, V)$ (viewed as a $\Gamma_1$-module via $\varphi$) is relatively injective as a normed $\mathbb{R}[\Gamma_1]$-module: given a strongly injective $\Gamma_1$-morphism $\iota \colon A \to B$ with linear splitting $\sigma$ ($\|\sigma\| \le 1$) and a bounded $\Gamma_1$-morphism $\alpha \colon A \to C^n_b(\Gamma_2, V)$, choosing a set-theoretic section $s \colon \Gamma_2 \to \Gamma_1$ of $\varphi$ and averaging $\alpha \circ \sigma$ over $K$ via $m$ (using the dual module structure $V = E'$ to evaluate against $e \in E$) produces a $\Gamma_1$-morphism $\beta \colon B \to C^n_b(\Gamma_2, V)$ extending $\alpha$ with $\|\beta\| \le \|\alpha\|$ (Frigerio Lemma 4.22). Because $0 \to V \to C^\bullet_b(\Gamma_2, V)$ is also a strong resolution of $V$ as a $\Gamma_1$-module with $\Gamma_1$-invariants coinciding with $\Gamma_2$-invariants, the fundamental lemma identifies $H^n_b(\Gamma_2, V)$ with $H^n_b(\Gamma_1, V)$ via $\varphi^*$. Moreover, $\Gamma_2$ is an amenable $\Gamma_1$-set with stabilizers conjugate to $K$, so averaging along $K$-cosets yields a norm non-increasing $\Gamma_1$-chain map $C^\bullet_b(\Gamma_1, V) \to C^\bullet_b(\Gamma_2, V)$ extending $\mathrm{id}_V$ (Frigerio Theorem 4.23); since both $\varphi^*$ and this homotopy inverse have norm at most $1$, $\varphi^*$ is an isometric isomorphism.

## Depends on

- [Bounded cohomology of a discrete group](bounded-cohomology-of-a-group.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)
- [Quotient group by a normal subgroup](../../../group-basics/quotient-group.md)
- [Left-invariant mean on a group](../../../../Geometry/geometric-group-theory/amenable-groups/left-invariant-mean.md)

## Proof depends on

- [Fundamental lemma of homological algebra for bounded cohomology](fundamental-lemma-of-bounded-cohomology.md)
- [Relatively injective normed group module and strong resolution](relatively-injective-normed-g-module.md)
- [Left-invariant mean on a group](../../../../Geometry/geometric-group-theory/amenable-groups/left-invariant-mean.md)

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 4, Lemma 4.22, Theorem 4.23, Theorem 4.24, and Corollary 4.25.
- Mikhail Gromov, *Volume and bounded cohomology*, Publ. Math. IHÉS 56 (1982), 5–99, [DOI 10.5802/pmihes.3](https://doi.org/10.5802/pmihes.3), Section 3.1.
