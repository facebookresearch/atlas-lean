# Standard embedding from a Kurosh system

Let $G=\ast_{\alpha\in A}G_\alpha$ be a [free product of groups](free-product.md), let $H$ be a [subgroup](../../group-basics/subgroup.md) of $G$, and fix a [Kurosh system](kurosh-system.md) $\{D_\alpha,T_\alpha\mid\alpha\in A\}$. Write $\Sigma=H\backslash G$, let $\rho:G\to S_\Sigma$ be the action map for right multiplication, where $S_\Sigma$ is the group of permutations of $\Sigma$, and write the right cosets as $\{H_i\mid i\in I\}$, with $H_1=H$.

Fix $\alpha_0\in A$ and use the [associated elements](kurosh-system-elements.md) $y_{i,x}$ and $z_{i,\alpha}$, with $Z=\{z_{i,\alpha}\mid i\in I,\alpha\in A,z_{i,\alpha}\ne1\}$. Fix $\widetilde\Psi:G\to H\wr\rho(G)$ given by the [wreath homomorphism construction](kurosh-wreath-homomorphism.md) with $K=H$ and with every $\psi_u:uG_\alpha u^{-1}\cap H\to H$ and $\psi:Z\to H$ the inclusion.

Then $\widetilde\Psi$ is the standard wreath product embedding associated to the transversal $T_{\alpha_0}$: for every $g\in G$,

$$
\widetilde\Psi(g)=(F_g,\rho(g)),
\qquad
F_g(H_i)=\alpha_0(H_i)g\alpha_0(H_ig)^{-1}.
$$

Here $\alpha_0(H_i)$ is the representative of $H_i$ in $T_{\alpha_0}$, and $F_g:\Sigma\to H$. Consequently, $\pi_H\circ\widetilde\Psi|_H=\operatorname{id}_H$, where $\pi_H:H\wr\rho(H)\to H$ is evaluation of the function coordinate at $H$.

## Depends on

- [Kurosh system](kurosh-system.md)
- [Free product of monoids and groups](free-product.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Elements associated to a Kurosh system](kurosh-system-elements.md)
- [Wreath homomorphism associated to a Kurosh system](kurosh-wreath-homomorphism.md)

## Proof depends on

- [Wreath homomorphism associated to a Kurosh system](kurosh-wreath-homomorphism.md)
- [Elements associated to a Kurosh system](kurosh-system-elements.md)
- [Free product of monoids and groups](free-product.md)

## Expansion

- Define the *permutational wreath product* $A\wr G$ of a group $A$ by a group $G$ acting on a set $\Sigma$ on the right as the semidirect product $A^\Sigma\rtimes G$, where $A^\Sigma$ is the group of functions $\Sigma\to A$ under pointwise multiplication and $G$ acts on it by $({}^g f)(s)=f(sg)$ (Ribes and Steinberg, 2010, §2.2, pp. 51–52).
- Prove that for a right-coset transversal $\{t_{H_i}\}$ of $H$ in $G$ with $t_H=1$, the map $g\mapsto(f_g,\rho(g))$, where $f_g(H_i)=t_{H_i}gt_{H_ig}^{-1}$, is an injective group homomorphism $G\to H\wr\rho(G)$ (used without proof in Ribes and Steinberg, 2010, §4.3, proof of Proposition 4.3.4, citing Theorem 2.3.1).
- Prove that evaluation at $H$ defines a group homomorphism $\pi_H:H\wr\rho(H)\to H$ (used without proof in Ribes and Steinberg, 2010, §4.3, Proposition 4.3.4, citing Lemma 2.3.4).
- Prove that evaluation at $H$ composed with the standard wreath product embedding restricted to $H$ is $\operatorname{id}_H$ (used without proof in Ribes and Steinberg, 2010, §4.3, Proposition 4.3.4, citing Lemma 2.3.4).

## Sources

- Luis Ribes and Benjamin Steinberg, *A wreath product approach to classical subgroup theorems*, L’Enseignement Mathématique 56 (2010), 49–72, [publisher text](https://ems.press/content/serial-article-files/44207?nt=1), Proposition 4.3.4.
