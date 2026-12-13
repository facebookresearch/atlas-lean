# Tate's normalized traces on a totally ramified Z_p-extension

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$ (for instance a finite extension of $\mathbb{Q}_p$), $\bar K$ an algebraic closure of $K$, $v_K$ the valuation of $\bar K$ extending the normalized valuation of $K$ ($v_K(K^\times) = \mathbb{Z}$), and $e = v_K(p)$. Let $K_\infty \subset \bar K$ be a totally ramified Galois extension of $K$ with $\Gamma = \operatorname{Gal}(K_\infty/K) \cong \mathbb{Z}_p$. For $n \ge 0$ let $\Gamma_n = \Gamma^{p^n} \cong p^n\mathbb{Z}_p$ and $K_n = K_\infty^{\Gamma_n}$, so that $[K_n : K] = p^n$ and $K_\infty = \bigcup_n K_n$; let $\gamma$ be a topological generator of $\Gamma$ and $\gamma_n = \gamma^{p^n}$, a topological generator of $\Gamma_n$. Let $\hat K_\infty$ be the completion of $K_\infty$ for $v_K$, to which the action of $\Gamma$ extends by continuity. For $n \ge 0$, **Tate's normalized trace** is the map

$$R_n \colon K_\infty \to K_n, \qquad R_n(x) = p^{-m} \operatorname{Tr}_{K_{n+m}/K_n}(x) \quad \text{if } x \in K_{n+m},$$

which does not depend on $m$. It is $K_n$-linear, is the identity on $K_n$, and commutes with the action of $\Gamma$ (which is abelian); write $R = R_0$. Then:

1. there is a constant $d > 0$ such that $v_K(x - R(x)) \ge v_K(\gamma x - x) - d$ for all $x \in K_\infty$, and the same constant $d$ works when $K$, $R$, $\gamma$ are replaced by $K_n$, $R_n$, $\gamma_n$;
2. each $R_n$ is continuous, hence extends uniquely to a continuous $K_n$-linear map $R_n \colon \hat K_\infty \to K_n$, still commuting with $\Gamma$; moreover, for every $c > 0$ there is $n(c)$ such that $v_K(R_n(x)) \ge v_K(x) - c$ for all $n \ge n(c)$ and all $x \in \hat K_\infty$;
3. for each $n$, the space $X_n = \{x \in \hat K_\infty : R_n(x) = 0\}$ is a closed $K_n$-subspace of $\hat K_\infty$, and
    1. $\hat K_\infty = K_n \oplus X_n$;
    2. $\gamma_n - 1$ is bijective on $X_n$, with continuous inverse satisfying $v_K((\gamma_n - 1)^{-1}(x)) \ge v_K(x) - d$ for $x \in X_n$;
    3. if $\lambda \in 1 + \mathfrak{m}_K$ is a principal unit that is not a root of unity, then $\gamma_n - \lambda$ has a continuous inverse on $\hat K_\infty$.

## Proof depends on

- [Tate's trace estimate for a totally ramified Z_p-extension](ramification-estimates-for-z-p-extensions/tate-s-trace-estimate-for-a-totally-ramified-z-p-extension.md), for the trace estimate (1.71) of Corollary 1.99, $v_K(p^{-n}\operatorname{Tr}_{K_n/K}(x)) \ge v_K(x) - c$ for $x \in K_n$, which gives the continuity of the $R_n$ (clause 2), and for the step estimate $v_K(p^{-1}\operatorname{Tr}_{K_{n+1}/K_n}(x)) \ge v_K(x) - ap^{-n}$ (its clause 2, from Proposition 1.98 and Corollary 1.79), used in the induction (1.74) that proves clause 1
- the transitivity of traces in towers of finite separable extensions, for the independence of $R_n$ from $m$ (Fontaine–Ouyang, Remark 1.101), together with finite-dimensional linear algebra (the injective operator $\gamma - 1$ on the finite-dimensional $K$-spaces $K_m \cap X_0$ is bijective) and the convergence of a Neumann series of bounded operators on the complete space $X_0$, in the proof of clause 3

## Expansion

This node is still to be broken down. Clause 1 and parts 2 and 3 of clause 3 are stated here following Fontaine–Ouyang (Proposition 1.102, Remark 1.103 and Proposition 1.104, pp. 38–40); a good expansion settles them from a source that establishes them.

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §14.1, p. 238: the normalized traces $R_{M,n}(x) = p^{-(m-n)} \operatorname{Tr}_{L_m/L_n}(x)$, independent of $m$ and the identity on $L_n$; Lemma 14.1.4 with its proof (for every $c_2 > 0$, $v(R_{M,n}(x)) \ge v(x) - c_2$ for all large $n$, from Proposition 13.1.9 and the different), and the continuous extension to the completion, which splits off $L_n$ as a closed subspace.
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.2, p. 37 (setting: $K_\infty/K$ totally ramified with group $\Gamma \cong \mathbb{Z}_p$, $\Gamma_n$, $K_n$, $\gamma$, $\gamma_n$);
  Definition 1.100 and Remark 1.101, p. 38 (the normalized traces (1.72)); Proposition 1.102, pp. 38–39 ((1.73), proved by the induction (1.74) with $c_1 = e$, $c_{n+1} = c_n + ap^{-n}$); Remark 1.103, p. 39 (the same constant $d$ over $K_n$); p. 39 (by Corollary 1.99, $R_n$ is continuous and extends to $\hat K_\infty$; $X_n$ (1.75)); Proposition 1.104 (1)–(3), p. 39, with its proof, p. 40 ("If $\lambda$ is a principal unit which is not a root of unity"; the field of $\lambda$ is not specified there, and the proof treats $\lambda \in K$, $\lambda \ne 1$). §4.3.2, p. 98, (4.10)–(4.11): constants $c_1$, $c_2$ independent of $r$ with $v(R_r(x)) \ge v(x) - c_1$ on $\hat K_\infty$ and $v((\gamma_r - 1)^{-1}x) \ge v(x) - c_2$ on $X_r$, deduced from Corollary 1.99 and Proposition 1.104; proof of Lemma 4.22, p. 99 ($R_i$ is $K_i$-linear and commutes with $\gamma_r$).
