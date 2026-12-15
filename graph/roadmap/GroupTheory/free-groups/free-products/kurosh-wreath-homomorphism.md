# Wreath homomorphism associated to a Kurosh system

Let $G=\ast_{\alpha\in A}G_\alpha$ be a [free product of groups](free-product.md), let $H$ be a [subgroup](../../group-basics/subgroup.md) of $G$, and fix a Kurosh system $\{D_\alpha,T_\alpha\mid\alpha\in A\}$. Set $\Sigma=H\backslash G$, and let $\rho:G\to S_\Sigma$ be the action map for right multiplication, where $S_\Sigma$ is the group of permutations of $\Sigma$. Write the right cosets as $\{H_i\mid i\in I\}$, with $H_1=H$.

Fix $\alpha_0\in A$, use the [associated elements](kurosh-system-elements.md) $y_{i,x}$ and $z_{i,\alpha}$, and put

$$
Z=\{z_{i,\alpha}\mid i\in I,\ \alpha\in A,\ z_{i,\alpha}\ne1\}.
$$

Let $K$ be a group. For each $\alpha\in A$ and $u\in D_\alpha$, let $\psi_u:uG_\alpha u^{-1}\cap H\to K$ be a group homomorphism, and let $\psi:Z\to K$ be a map. Extend $\psi$ to $Z\cup\{1\}$ by $\psi(1)=1$. Write $K\wr\rho(G)$ for the permutational wreath product for the action on $\Sigma$.

For each $\alpha\in A$, there exists a group homomorphism $\Psi_\alpha:G_\alpha\to K\wr\rho(G)$ given by

$$
\Psi_\alpha(x)=(f_x,\rho(x)),
\qquad
f_x(H_i)=\psi(z_{i,\alpha})^{-1}\psi_u(y_{i,x})\psi(z_{j,\alpha}),
$$

where $f_x:\Sigma\to K$, $H_ix=H_j$ and $u=\alpha(H_iG_\alpha)$. The induced homomorphism $\Psi:G\to K\wr\rho(G)$ satisfies $\theta\circ\Psi=\rho$, where $\theta:K\wr\rho(G)\to\rho(G)$ is the projection.

## Depends on

- [Free product of monoids and groups](free-product.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Elements associated to a Kurosh system](kurosh-system-elements.md)

## Proof depends on

- [Free product of monoids and groups](free-product.md)
- [Elements associated to a Kurosh system](kurosh-system-elements.md)

## Expansion

- Define a Kurosh system of right-coset transversals and double-coset representatives (Ribes–Steinberg, Definition 4.2.1).
- Define the permutational wreath product of a group by a permutation group acting on an arbitrary right set (Ribes–Steinberg, §2.2).

## Sources

- Luis Ribes and Benjamin Steinberg, *A wreath product approach to classical subgroup theorems*, L’Enseignement Mathématique 56 (2010), 49–72, [publisher text](https://ems.press/content/serial-article-files/44207?nt=1), Proposition 4.3.1.
