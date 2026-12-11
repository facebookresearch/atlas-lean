# Totally ramified layers of the cyclotomic tower after a finite unramified extension

This node is still to be broken down. Let $k$, $K_0 = W(k)[1/p]$, $\bar K$ and $(\varepsilon^{(n)})_{n \ge 0}$ be as in [Galois conjugates of uniformizers along the cyclotomic tower](../conjugates-of-uniformizers-along-the-cyclotomic-tower.md), and let $L \subset \bar K$ be a finite Galois extension of $K_0$. Then there is a finite unramified extension $K_0'$ of $K_0$ contained in $\bar K$ such that, with $K'_{0,n} = K_0'(\varepsilon^{(n)})$ and $L'_n = K'_{0,n}L$, the extension $L'_n/K'_{0,n}$ is totally ramified for every $n \ge 0$. This is the reduction in Fontaine–Ouyang's proof of their Theorem 5.13.

## Depends on

- [Galois conjugates of uniformizers along the cyclotomic tower](../conjugates-of-uniformizers-along-the-cyclotomic-tower.md), for $k$, $K_0$, $\bar K$ and the $\varepsilon^{(n)}$

## Proof depends on

- the steps listed under Expansion

## Expansion

A good expansion states and links:

1. $K_0(\varepsilon^{(n)})/K_0$ is totally ramified for every $n$, and the residue field of $L(\mu_{p^\infty}) = \bigcup_n L(\varepsilon^{(n)})$ is a finite extension of the residue field of $L$ (Fontaine–Ouyang, Lemma 4.11, p. 93, with $n(K_0) = 0$);
2. the finite unramified extension of $K_0$ inside $\bar K$ with a given finite residue field extension, as in [Finite unramified extensions with a prescribed residue field](../../../../discriminants-ramification/maximal-unramified-subextension/exists-is-finite-unramified-residue-fiel.md), and the [Maximal unramified subextension](../../../../discriminants-ramification/maximal-unramified-subextension/maximal-unramified-subextension.md) of a finite extension, from which the total ramification of $L'_n/K'_{0,n}$ follows.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
  <http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  - proof of Theorem 5.13, p. 122: "Let $K_{0,n} = K_0(\varepsilon^{(n)})$ and $L_n = K_{0,n}L$, then $L_n/K_{0,n}$ is Galois with Galois group $J_n = \operatorname{Gal}(L_n/K_{0,n})$ and for $n$ large, we have $J_n = J_{n+1} = \cdots := J$. Since $\bar k \subset \mathcal{O}_{\overline{E}_0}$, replacing $K_0$ by a finite unramified extension, we may assume $L_n/K_{0,n}$ is totally ramified for any $n$."
  - §4.2, Lemma 4.11, p. 93: "There exists a constant $n = n(L) \in \mathbb{N}$ such that (1) $L^{\mathrm{cyc}}/L(\mu_{p^n})$ is totally ramified and hence $k_L^c := k_{L^{\mathrm{cyc}}}$ is a finite extension of $k_L$"; "If moreover $L = L_0$, then one can take $n(L_0) = 0$."
