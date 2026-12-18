# Continuous cohomology of a countable inverse limit of finite modules

This node is still to be broken down. Let $G$ be a profinite group and $A$ a compact $G$-module with a presentation
$A = \varprojlim_{n \in \mathbb{N}} A_n$ as a countable inverse limit of finite discrete $G$-modules. Then for every
$i \ge 1$ there is a natural exact sequence

$$
0 \longrightarrow \varprojlim\nolimits^1_n H^{i-1}(G, A_n) \longrightarrow H^i_{\mathrm{cts}}(G, A)
\longrightarrow \varprojlim_n H^i(G, A_n) \longrightarrow 0
$$

of [continuous cohomology](continuous-cohomology.md) groups, with $H^j(G, A_n) = H^j_{\mathrm{cts}}(G, A_n)$ for the
discrete modules $A_n$ and $\varprojlim^1$ the [first derived limit](first-derived-limit-of-a-tower.md).

## Expansion

- Prove that for left exact additive functors $F: \mathcal{A} \to \mathcal{A}_0$ and $F_0: \mathcal{A}_0 \to \mathcal{A}_{00}$ between abelian categories with $\mathcal{A}$ and $\mathcal{A}_0$ having sufficiently many injectives, if $F$ sends injective objects to $F_0$-acyclic objects, then for every object $A$ of $\mathcal{A}$ there is a cohomological spectral sequence $E_2^{pq} = R^pF_0(R^qF(A)) \Rightarrow R^{p+q}(F_0 \circ F)(A)$ (stated without proof in Neukirch, Schmidt and Wingberg, 2020, Chapter II, §6, Theorem (2.6.6), p. 132).
- Prove that for an inverse system of discrete $G$-modules $(A_n)$, the right derived [functors](../../../../CategoryTheory/categories-and-functors/functor.md) of the composite of the inverse limit with $H^0(G,-)$ fit into short exact sequences $0 \to \varprojlim^1_n H^{i-1}(G,A_n) \to R^i(\varprojlim_n H^0(G,-))(A_n) \to \varprojlim_n H^i(G,A_n) \to 0$ for every $i \ge 1$ (Neukirch, Schmidt and Wingberg, 2020, proof of Theorem (2.7.5), p. 141).
- Prove that $H^0(G,-)$ sends injective $G$-modules to injective [abelian groups](../../../../GroupTheory/group-basics/abelian-group.md) (stated without proof in Neukirch, Schmidt and Wingberg, 2020, proof of Theorem (2.7.5), p. 141).
- Prove that an inverse system $(I_n, d_n)$ indexed by $\mathbb{N}$ in an abelian category with enough injectives is an injective object of the category of such inverse systems if and only if every $I_n$ is injective and every $d_n$ is a split surjection (stated without proof in Neukirch, Schmidt and Wingberg, 2020, Chapter II, §7, p. 138).
- Prove that for $(A_n)$ finite discrete $G$-modules with $A = \varprojlim_n A_n$, the subsystem $A^0_n = \bigcap_m \mathrm{im}(A_{n+m} \to A_n)$ has surjective transition maps (stated without proof in Neukirch, Schmidt and Wingberg, 2020, proof of Theorem (2.7.5), p. 142).
- Prove that $A \cong \varprojlim_n A^0_n$ as topological $G$-modules for $A^0_n = \bigcap_m \mathrm{im}(A_{n+m} \to A_n)$ (stated without proof in Neukirch, Schmidt and Wingberg, 2020, proof of Theorem (2.7.5), p. 142).
- Prove that the cokernel of the natural inclusion $(A^0_n) \hookrightarrow (A_n)$ is an ML-zero inverse system, that is, for each $n$ there is $m \ge 1$ such that its transition map from index $n+m$ to index $n$ is zero (stated without proof in Neukirch, Schmidt and Wingberg, 2020, proof of Theorem (2.7.5), p. 142).
- Prove that for every $n \in \mathbb{N}$, the standard homogeneous resolution $X^\bullet(G, A_n)$ is an acyclic resolution of $A_n$ (Neukirch, Schmidt and Wingberg, 2020, Chapter I, §3, p. 33).
- Prove that if $(A_n)$ has surjective transition maps then for every $i \ge 0$, the inverse system $(C^i(G, A_n))_n$ of abelian groups has surjective transition maps (stated without proof in Neukirch, Schmidt and Wingberg, 2020, proof of Theorem (2.7.5), p. 142).
- Prove that the inverse systems $(X^i(G, A_n))_n$ are acyclic for the inverse limit of $H^0(G,-)$ (stated without proof in Neukirch, Schmidt and Wingberg, 2020, proof of Theorem (2.7.5), p. 142).

## Depends on

- [Continuous cohomology](continuous-cohomology.md), for $H^i_{\mathrm{cts}}(G, -)$
- [The first derived limit of a tower](first-derived-limit-of-a-tower.md), for $\varprojlim^1$

## Proof depends on

- [The first derived limit of a tower](first-derived-limit-of-a-tower.md), for $\varprojlim^1$ as a cokernel and
  the vanishing of $\varprojlim^p$ for $p \ge 2$
- [Vanishing of derived limits for ML-zero systems](vanishing-of-derived-limits-for-ml-zero-systems.md)
- [Continuous cochains as an inverse limit](continuous-cochains-as-an-inverse-limit.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter II, §7, Theorem (2.7.5) and its
  proof, pp. 141–142, with the preparations on inverse systems, pp. 138–139. The statement, p. 141 (for $i = 0$
  the left-hand term is $0$):

  > (2.7.5) Theorem. Suppose that the compact $G$-module $A$ has a presentation $A = \varprojlim_{n \in \mathbb{N}} A_n$
  > as a countable inverse limit of finite, discrete $G$-modules. Then there exists a natural exact sequence
  > $0 \longrightarrow \varprojlim^1_n H^{i-1}(G, A_n) \longrightarrow H^i_{\mathrm{cts}}(G, A) \longrightarrow \varprojlim_n H^i(G, A_n) \longrightarrow 0.$
- Version read for the located steps: NSW2.3.pdf, electronic edition version 2.3 (May 2020) from the authors' page, 840 pages, SHA-256 abbb7cdefc9ecb3350286c3cba36fe36a90c103257ff8f64173e09a50afdcb91.
