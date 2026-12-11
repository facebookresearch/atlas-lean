# The separable closure of k((π)) is dense in Frac R

This node is still to be broken down. Let $K_0 = W(k)[1/p]$, $\bar K$, $R$, $\pi$ and the projections $\theta_m \colon R \to \mathcal{O}_{\bar K}/p\mathcal{O}_{\bar K}$, $(x_n)_{n \ge 0} \mapsto x_m$, be as in [The invariants of R under the Galois group of the cyclotomic extension of K_0](../h-invariants-of-r-for-the-cyclotomic-tower.md). Let $E_0 = k((\pi)) \subset \operatorname{Frac} R$, let $\overline{E}_0$ and $E_0^s$ be the algebraic closure and the separable closure of $E_0$ in $\operatorname{Frac} R$, and let $\mathcal{O}_{\overline{E}_0} = \overline{E}_0 \cap R$. Then:

1. $\theta_0(\mathcal{O}_{\overline{E}_0}) = \mathcal{O}_{\bar K}/p\mathcal{O}_{\bar K}$;
2. $\overline{E}_0$ is dense in $\operatorname{Frac} R$;
3. $E_0^s$ is dense in $\operatorname{Frac} R$.

## Depends on

- [The invariants of R under the Galois group of the cyclotomic extension of K_0](../h-invariants-of-r-for-the-cyclotomic-tower.md), for the setting, $\pi$ and the $\theta_m$
- [Fontaine's ring R and its valuation](../../period-rings/ring-r-and-b-dr/the-ring-r.md)

## Proof depends on

- [Finite Galois extensions of K_0 modulo p inside the algebraic closure of k((π))](reductions-mod-p-in-the-closure-of-e0.md), for clause 1, as $\mathcal{O}_{\bar K}$ is the union of the $\mathcal{O}_L$ over the finite Galois extensions $L$ of $K_0$ in $\bar K$
- [The fraction field of R is algebraically closed](../../period-rings/ring-r-and-b-dr/frac-r-is-algebraically-closed.md), so that $\overline{E}_0$ is algebraically closed and clause 1 gives $\theta_m(\mathcal{O}_{\overline{E}_0}) = \mathcal{O}_{\bar K}/p\mathcal{O}_{\bar K}$ for every $m$
- [Fontaine's ring R and its valuation](../../period-rings/ring-r-and-b-dr/the-ring-r.md), for $R = \varprojlim \mathcal{O}_{\bar K}/p\mathcal{O}_{\bar K}$ with the inverse limit topology, so that $\mathcal{O}_{\overline{E}_0}$ is dense in $R$ and $\overline{E}_0$ in $\operatorname{Frac} R$
- the steps listed under Expansion, for clause 3

## Expansion

A good expansion states and links:

1. the completion of a separably closed nonarchimedean valued field is algebraically closed (Fontaine–Ouyang, proof of Theorem 5.13, p. 122, use it for $E_0^s$), so that the closure of $E_0^s$ in the complete field $\operatorname{Frac} R$ is algebraically closed and contains $\overline{E}_0$. Brinon–Conrad, Exercise 13.7.6 (1), p. 231, pose the case of the separable closure of a complete discretely valued field of characteristic $p$. Related pages: [Approximation by irreducible separable polynomials over a dense field](../../../../../p-adic-numbers/krasner-s-lemma/exists-monic-and-nat-degree-eq-and-l1-no.md) and [Closest conjugate roots of nearby monic polynomials](../../../../../p-adic-numbers/krasner-s-lemma/exists-is-closest-conjugate-root-of-l1-n.md).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
  <http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  - proof of Theorem 5.13, p. 122: "Let us first show that $E_0^s$ is dense in $\operatorname{Fr} R$. As $E_0^s$ is separably closed, $\widehat{E_0^s}$ is algebraically closed. Let $\overline{E}_0$ be the algebraic closure of $E_0$ in $\operatorname{Fr} R$. It is enough to check that $\overline{E}_0$ is dense in $\operatorname{Fr} R$. In other words, we need to prove that $\mathcal{O}_{\overline{E}_0}$ is dense in $R$. As $R$ is the inverse limit of $\mathcal{O}_{\overline{K}}/p\mathcal{O}_{\overline{K}}$, it is enough to show that $\theta_m(\mathcal{O}_{\overline{E}_0}) = \mathcal{O}_{\overline{K}}/p\mathcal{O}_{\overline{K}}$, for all $m \in \mathbb{N}$. As $\overline{E}_0$ is algebraically closed, it suffices to show that $\theta_0(\mathcal{O}_{\overline{E}_0}) = \mathcal{O}_{\overline{K}}/p\mathcal{O}_{\overline{K}}$."
  - p. 123: "This proves (5.10) and the first part of the theorem."
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: Exercise 13.7.6 (1), p. 231: "Let $E$ is a complete discrete valuation field of characteristic $p > 0$, $\overline{E}$ an algebraic closure and $E_s$ the separable closure of $E$ in $\overline{E}$. Show that $\widehat{E_s} = \widehat{\overline{E}}$."
