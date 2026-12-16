# Kurosh subgroup theorem

Let $(G_i)_{i\in I}$ be a family of groups, let $G=\ast_{i\in I}G_i$, and let $H\le G$. There are a free subgroup $F\le H$ and, for each $i$, a set $T_i$ of representatives of the double cosets $H\backslash G/G_i$ such that

$$H\cong F\ast\mathop{\ast}_{i\in I}\mathop{\ast}_{t\in T_i}(H\cap tG_it^{-1}).$$

The isomorphism is induced by the inclusions of these subgroups into $H$. Trivial intersection factors may be omitted; $F$ may be trivial. No finite-generation assumption is made.

## Depends on

- [Free product of monoids and groups](free-product.md)
- [Free group](../free-group.md)
- [Subgroup](../../group-basics/subgroup.md)

## Proof depends on

- [Kurosh systems exist](kurosh-systems-exist.md)
- [Elements associated to a Kurosh system](kurosh-system-elements.md)
- [Wreath homomorphism associated to a Kurosh system](kurosh-wreath-homomorphism.md)
- [Naturality of the wreath homomorphism of a Kurosh system](kurosh-wreath-homomorphism-naturality.md)
- [Standard embedding from a Kurosh system](kurosh-standard-embedding.md)

## Expansion

- Define the *permutational wreath product* $A\wr G$ of a group $A$ by a group $G$ acting on a set $\Sigma$ on the right as the semidirect product $A^\Sigma\rtimes G$, where $A^\Sigma$ is the group of functions $\Sigma\to A$ under pointwise multiplication and $G$ acts on it by $({}^g f)(s)=f(sg)$ (Ribes and Steinberg, 2010, §2.2, pp. 51–52).
- Prove that evaluation at $H$ defines a group homomorphism $\pi_K:K\wr\rho(H)\to K$ for every group $K$ (used without proof in Ribes and Steinberg, 2010, §4.3, proof of Theorem 4.3.5, citing Lemma 2.3.4).
- Prove that the function coordinates of a homomorphism $\Psi:G\to K\wr\rho(G)$, written $\Psi(g)=(f_g,\rho(g))$, satisfy $f_{ab}(s)=f_a(s)f_b(sa)$ for $a,b\in G$ and $s\in H\backslash G$ (used without proof in Ribes and Steinberg, 2010, §4.3, proofs of Lemma 4.3.3 and Theorem 4.3.5).
- Prove that the function coordinates of a homomorphism $\Psi:G\to K\wr\rho(G)$, written $\Psi(g)=(f_g,\rho(g))$, satisfy $f_{g^{-1}}(s)=f_g(sg^{-1})^{-1}$ for $g\in G$ and $s\in H\backslash G$ (used without proof in Ribes and Steinberg, 2010, §4.3, proof of Theorem 4.3.5).

## Sources

- Luis Ribes and Benjamin Steinberg, *A wreath product approach to classical subgroup theorems*, L’Enseignement Mathématique 56 (2010), 49–72, [publisher text](https://ems.press/content/serial-article-files/44207?nt=1), Theorem 4.3.5.
