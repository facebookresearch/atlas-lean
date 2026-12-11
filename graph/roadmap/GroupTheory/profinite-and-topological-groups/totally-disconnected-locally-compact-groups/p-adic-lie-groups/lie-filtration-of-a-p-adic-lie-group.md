# Lie filtration of a p-adic Lie group

Let $p$ be a prime and $G$ a $p$-adic Lie group of dimension $d > 0$, that is, a [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-groups/lie-group.md) with $\mathbb{k} = \mathbb{Q}_p$, modelled on $\mathbb{Q}_p^d$ (without boundary), of analytic class $C^\omega$. A **Lie filtration** of $G$ is a sequence $(G(n))_{n \ge 1}$ of open normal subgroups of $G$ (Fontaine–Ouyang treat the quotients $G/G(n)$ as Galois groups of finite subextensions) such that $G(1)$ is a non-trivial [pro-$p$ group](../../free-pro-p-groups/is-pro-p.md) and, for every $n \ge 1$,

$$G(n) = G(n+1)^{p^{-1}} = \{s \in G : s^p \in G(n+1)\}.$$

## Depends on

- [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-groups/lie-group.md), for $p$-adic Lie groups: Lie groups over $\mathbb{Q}_p$ of analytic class, modelled on $\mathbb{Q}_p^d$ (Mathlib's `LieGroup 𝓘(ℚ_[p], Fin d → ℚ_[p]) ω G`)
- [Pro-$p$ group](../../free-pro-p-groups/is-pro-p.md), for $G(1)$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, p. 34 ("We now suppose $G$ is a $p$-adic Lie group of dimension $d > 0$ with a Lie filtration $\{G(n)\}$, which means that $G(1)$ is a non-trivial pro-$p$ group and that $G(n) = G(n+1)^{p^{-1}} = \{s \in G \mid s^p \in G(n+1)\}$", and (1.61), $v_n = v_{G/G(n)}$); p. 35, the proof of Proposition 1.91 ($(G : G(n)) = p^{nd}$). Fontaine–Ouyang follow S. Sen, "Ramification in p-adic Lie extensions", Invent. Math. 17 (1972), 44–50 (§1.4.1, p. 32: "We follow the beautiful paper of Sen [Sen72]").
