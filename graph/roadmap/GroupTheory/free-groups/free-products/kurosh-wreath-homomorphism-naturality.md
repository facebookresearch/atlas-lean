# Naturality of the wreath homomorphism of a Kurosh system

Let $G=\ast_{\alpha\in A}G_\alpha$ be a [free product of groups](free-product.md), let $H$ be a [subgroup](../../group-basics/subgroup.md) of $G$, fix a [Kurosh system](kurosh-system.md) $\{D_\alpha,T_\alpha\mid\alpha\in A\}$ and $\alpha_0\in A$, and let $\rho:G\to S_\Sigma$, $Z$ and the homomorphism $\Psi:G\to K\wr\rho(G)$ built from group homomorphisms $\psi_u:uG_\alpha u^{-1}\cap H\to K$ and a map $\psi:Z\to K$ be as in [the wreath homomorphism associated to a Kurosh system](kurosh-wreath-homomorphism.md).

Let $K'$ be another group, let $\psi'_u:uG_\alpha u^{-1}\cap H\to K'$ be group homomorphisms, let $\psi':Z\to K'$ be a map, extend $\psi'$ to $Z\cup\{1\}$ by $\psi'(1)=1$, let $\Psi':G\to K'\wr\rho(G)$ be the homomorphism constructed from these data, and let $\gamma:K'\to K$ be a group homomorphism such that $\gamma\circ\psi'_u=\psi_u$ for every $\alpha$ and $u$ and $\gamma\circ\psi'=\psi$. Write $\pi_K:K\wr\rho(H)\to K$ and $\pi_{K'}:K'\wr\rho(H)\to K'$ for evaluation of the function coordinate at $H$. Then

$$
(\gamma\wr\rho(H))\circ\Psi'|_H=\Psi|_H
\qquad\text{and}\qquad
\gamma\circ\pi_{K'}=\pi_K\circ(\gamma\wr\rho(H)),
$$

where $\gamma\wr\rho(H):K'\wr\rho(H)\to K\wr\rho(H)$ is induced by $\gamma$.

## Depends on

- [Kurosh system](kurosh-system.md)
- [Free product of monoids and groups](free-product.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Wreath homomorphism associated to a Kurosh system](kurosh-wreath-homomorphism.md)

## Proof depends on

- [Wreath homomorphism associated to a Kurosh system](kurosh-wreath-homomorphism.md)

## Expansion

- Define, for a group homomorphism $\beta\colon A\to B$, the homomorphism $\beta\wr G\colon A\wr G\to B\wr G$ by $(f,g)\mapsto(\beta\circ f,g)$ for $f\in A^\Sigma$ and $g\in G$ (Ribes and Steinberg, 2010, Proposition 2.2.1(b), p. 52).
- Prove that for every group homomorphism $\gamma:K'\to K$, every group $P$ of permutations of a set $\Sigma$ and every $\sigma\in\Sigma$, evaluation of the function coordinate at $\sigma$ satisfies $\gamma\circ\mathrm{ev}_\sigma=\mathrm{ev}_\sigma\circ(\gamma\wr P)$ on $K'\wr P$ (used without proof in Ribes and Steinberg, 2010, §4.3, Corollary 4.3.2, citing Lemma 2.3.4).

## Sources

- Luis Ribes and Benjamin Steinberg, *A wreath product approach to classical subgroup theorems*, L’Enseignement Mathématique 56 (2010), 49–72, [publisher text](https://ems.press/content/serial-article-files/44207?nt=1), Corollary 4.3.2.
