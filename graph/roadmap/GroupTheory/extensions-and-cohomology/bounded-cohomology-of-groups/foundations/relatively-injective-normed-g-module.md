# Relatively injective normed group module and strong resolution

A normed $\mathbb{R}[\Gamma]$-module $E$ is relatively injective if bounded $\Gamma$-morphisms extend along norm-one linearly split injections without increasing norm; a strong resolution is an augmented complex of normed $\mathbb{R}[\Gamma]$-modules admitting a norm-one linear contracting homotopy.

**Definition.** Let $\Gamma$ be a discrete group.

1. A bounded $\Gamma$-morphism $\iota \colon A \to B$ of normed $\mathbb{R}[\Gamma]$-modules is **strongly injective** (or **admissible**) if there exists a bounded $\mathbb{R}$-linear map $\sigma \colon B \to A$ (not required to be $\Gamma$-equivariant) such that $\sigma \circ \iota = \mathrm{id}_A$ and $\|\sigma\| \le 1$.
2. A normed $\mathbb{R}[\Gamma]$-module $E$ is **relatively injective** if for every strongly injective morphism $\iota \colon A \to B$ and every bounded $\Gamma$-morphism $\alpha \colon A \to E$, there exists a bounded $\Gamma$-morphism $\beta \colon B \to E$ such that $\beta \circ \iota = \alpha$ and $\|\beta\| \le \|\alpha\|$.
3. An augmented cochain complex of normed $\mathbb{R}[\Gamma]$-modules

    $$
    0 \longrightarrow V \xrightarrow{\;\varepsilon\;} V^0 \xrightarrow{\;\delta^0\;} V^1 \xrightarrow{\;\delta^1\;} V^2 \longrightarrow \cdots
    $$

    is a **strong resolution** of $V$ if there exists a contracting homotopy of bounded $\mathbb{R}$-linear maps $k^n \colon V^n \to V^{n-1}$ ($n \ge 0$, with $V^{-1} = V$, $\delta^{-1} = \varepsilon$) satisfying $\|k^n\| \le 1$, $k^0 \circ \varepsilon = \mathrm{id}_V$, and $\delta^{n-1} \circ k^n + k^{n+1} \circ \delta^n = \mathrm{id}_{V^n}$ for all $n \ge 0$. It is a **relatively injective strong resolution** if every $V^n$ ($n \ge 0$) is relatively injective.

## Depends on

- [Normed and dual group modules](normed-and-dual-group-modules.md)

## Proof depends on

None.

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 4, Definition 4.9 and Sections 4.6–4.7.
- Nikolai V. Ivanov, *Foundations of the theory of bounded cohomology*, J. Soviet Math. 37 (1987), 1090–1115 (Russian original: Zap. Nauchn. Sem. LOMI 143, 1985), [DOI 10.1007/BF01086634](https://doi.org/10.1007/BF01086634), Section 3.
