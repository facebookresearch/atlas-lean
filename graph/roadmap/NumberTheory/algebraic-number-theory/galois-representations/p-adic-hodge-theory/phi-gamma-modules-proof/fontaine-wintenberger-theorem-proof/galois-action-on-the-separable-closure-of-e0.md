# The Galois action on k((π)) and its separable closure in Frac R

Let $K_0 = W(k)[1/p]$, $\bar K$, $R$, $\pi$, $K_0^{\mathrm{cyc}}$ and $H_{K_0} = \operatorname{Gal}(\bar K/K_0^{\mathrm{cyc}})$ be as in [The invariants of R under the Galois group of the cyclotomic extension of K_0](../h-invariants-of-r-for-the-cyclotomic-tower.md), with $G_{K_0} = \operatorname{Gal}(\bar K/K_0)$ acting on $\operatorname{Frac} R$ through $g((x^{(n)})_n) = (g(x^{(n)}))_n$. Let $E_0 = k((\pi)) \subset \operatorname{Frac} R$ and let $E_0^s$ be the separable closure of $E_0$ in $\operatorname{Frac} R$. Then for every $g \in G_{K_0}$,

$$g(E_0) = E_0, \qquad g(E_0^s) = E_0^s.$$

Moreover, for every $g \in H_{K_0}$ the restriction $g|_{E_0^s}$ lies in $\operatorname{Gal}(E_0^s/E_0)$, and $g \mapsto g|_{E_0^s}$ is a group homomorphism $H_{K_0} \to \operatorname{Gal}(E_0^s/E_0)$.

## Depends on

- [The invariants of R under the Galois group of the cyclotomic extension of K_0](../h-invariants-of-r-for-the-cyclotomic-tower.md), for the setting, $\pi$ and $H_{K_0}$
- [Fontaine's ring R and its valuation](../../period-rings/ring-r-and-b-dr/the-ring-r.md), for the action of $G_{K_0}$ on $\operatorname{Frac} R$

## Proof depends on

- [The element ε of R and the cyclotomic character](../../period-rings/ring-r-and-b-dr/the-element-epsilon.md), for $g(\pi) = (1 + \pi)^{\chi(g)} - 1$, whence $g(E_0) = E_0$
- [The invariants of R under the Galois group of an extension of K_0](../invariants-of-r-under-a-subgroup.md), with $L = K_0$, for $k \subset R^{G_{K_0}}$
- [Fontaine's ring R and its valuation](../../period-rings/ring-r-and-b-dr/the-ring-r.md), for the continuity of the action of $g$ on $\operatorname{Frac} R$ by field automorphisms
- [The invariants of R under the Galois group of the cyclotomic extension of K_0](../h-invariants-of-r-for-the-cyclotomic-tower.md), for $E_0 \subset (\operatorname{Frac} R)^{H_{K_0}}$: an element $a \in E_0^s$, a root of a separable $P \in E_0[X]$, is sent by $g \in G_{K_0}$ to a root of the separable polynomial $g(P) \in E_0[X]$, and by $g \in H_{K_0}$ to a root of $P$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
  <http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  - proof of Theorem 5.13, p. 123: "For any $a \in E_0^s$, let $P(x) = \sum_{i=0}^d \lambda_i X^i \in E_0[X]$ be a separable polynomial such that $P(a) = 0$. Then for any $g \in G_{K_0}$, $g(a)$ is a root of $g(P) = \sum_{i=0}^d g(\lambda_i) X^i$. To prove $g(a) \in E_0^s$, it is enough to show $g(E_0) = E_0$, which follows from the fact $g(\pi) = (1+\pi)^{\chi(g)} - 1$. Moreover, for any $g \in \operatorname{Gal}(\overline{K}/K_0^{\mathrm{cyc}})$, then $g(a)$ is a root of $P$. Thus for $g \in \operatorname{Gal}(\overline{K}/K_0^{\mathrm{cyc}})$, $g|_{E_0^s} \in \operatorname{Gal}(E_0^s/E_0)$, in other words, we get a homomorphism $\operatorname{Gal}(\overline{K}/K_0^{\mathrm{cyc}}) \longrightarrow \operatorname{Gal}(E_0^s/E_0)$."
