# Mackey decomposition formula

Let $G$ be a finite [group](../../../group-basics/group.md), let $H$ and $K$ be [subgroups](../../../group-basics/subgroup.md) of $G$, let $R$ be a [commutative ring with $1$](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), and let $V$ be an $RK$-[module](../../../../Algebra/modules/module.md). For a subgroup $L\le G$ and an $RL$-module $U$, write $U\uparrow_L^G=RG\otimes_{RL}U$ for the induced $RG$-module, on which $G$ acts through the left module structure of $RG$; for subgroups $L'\le L$, write $U\downarrow^L_{L'}$ for the restricted $RL'$-module, the same $R$-module with $L'$ acting as it does inside $L$; and for $g\in G$, write ${}^gU$ for the conjugate $R({}^gL)$-module, where ${}^gL=gLg^{-1}$, the same $R$-module on which $glg^{-1}$ acts as $l$ does. Write $H^g=g^{-1}Hg$, and let $[H\backslash G/K]$ be a set of representatives of the double cosets $HgK=\{hgk: h\in H,\ k\in K\}$. Then there is an isomorphism of $RH$-modules

$$
\bigl(V\uparrow_K^G\bigr)\downarrow^G_H\;\cong\;\bigoplus_{g\in[H\backslash G/K]}\Bigl({}^g\bigl(V\downarrow^K_{H^g\cap K}\bigr)\Bigr)\uparrow^H_{H\cap{}^gK},
$$

where ${}^g\bigl(V\downarrow^K_{H^g\cap K}\bigr)$ is a module for ${}^g(H^g\cap K)=H\cap{}^gK$.

## Depends on

- [Group](../../../group-basics/group.md)
- [Subgroup](../../../group-basics/subgroup.md)
- [Commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module](../../../../Algebra/modules/module.md)

## Proof depends on

- [Submodule](../../../../Algebra/modules/submodule.md)

## Expansion

- Prove that if an $RG$-module $M$ has an $R$-[submodule](../../../../Algebra/modules/submodule.md) $V$ such that $M$ is the direct sum of the distinct submodules $gV$ for $g\in G$, then $M\cong V\uparrow_H^G$, where $H=\{g\in G: gV=V\}$ (Webb, 2016, Proposition 4.3.2, pp. 55–56).

## Sources

- P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author's text of 23 February 2016, §5.2, Theorem 5.2.1 and its proof and the conjugate representation before it, pp. 76–77; §4.3, the induced module (p. 54) and restriction (p. 58).
