# Frame correspondence for the Fischer Servi interaction axiom

A CK frame $F=(W,e,\le,R)$ validates every instance of $I_{\Diamond\Box}$, the schema $(\Diamond\varphi\to\Box\psi)\to\Box(\varphi\to\psi)$, if and only if it has the following property (all variables range over $W$):

> For every $x,y,z$ with $xRy$, $y\le z$ and $z\ne e$, there are $u,v$ with $x\le u$, $uRv$ and $v\le z$ such that every $s\ge u$ either has $sRe$ or has an $R$-successor $t$ with $z\le t$.

## Proof sketch

A failure of the consequent at $x_0$ supplies $x_0\le xRy\le z$ with $z$ forcing $\varphi$ but not $\psi$, so $z\ne e$. The condition gives $u$ that forces $\Diamond\varphi$, but $v$ cannot force $\psi$ by persistence, so $u$ fails $\Box\psi$. Thus $x_0$ fails the antecedent as well. For necessity, apply the axiom to two letters assigned $\{t\in W:z\le t\}\cup\{e\}$ and $(W\setminus\{t\in W:t\le z\})\cup\{e\}$, respectively. The box of the implication fails at $x$. Validity then gives an extension of $x$ forcing the diamond of the first letter but not the box of the second. The failed box yields $uRv$ with $v\le z$; persistence carries the diamond to $u$, supplying the required successor condition at every $s\ge u$.

## Depends on

- [CK birelational models and frame validity](ck-birelational-model.md)
- [Hilbert derivability in IK, for the additional axiom schemata](ik-derivability.md)

## Proof depends on

None.

## Sources

- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, Lemma IV.2 and Proposition V.8; [arXiv:2408.00262v3](https://arxiv.org/pdf/2408.00262v3), PDF pp. 4, 7.
