# Unipotent action in the mixed Weil model for unitary groups

**Lemma (Wu, §2.5, (2.19)).** Let $E/F$ be a quadratic extension of number fields with adele rings $\mathbb A_E$ and $\mathbb A_F$. Let $X$ and $Y$ be finite-dimensional nondegenerate spaces over $E$, one Hermitian and the other skew-Hermitian. Write $X=L^+\oplus X_0\oplus L^-$, where $L^+$ and $L^-$ are perfectly paired isotropic subspaces of the same positive dimension and $X_0$ is the orthogonal complement of their sum. Let $\mathrm U(X)$ act on $X$ on the right, and let $P$ be the maximal parabolic subgroup stabilizing $L^-$. For an $\mathbb A_E$-linear map $\mu$ from the adelic extension of $L^+$ to that of $X_0$, define its adjoint $\mu^*$ from the adelic extension of $X_0$ to that of $L^-$ by

$$
\langle\mu(\ell),x\rangle_X=\langle\ell,\mu^*(x)\rangle_X,
$$

where $\langle\cdot,\cdot\rangle_X$ is the form on $X$ extended to $\mathbb A_E$. Define $n(\mu,0)$ to be the element of the adelic unipotent radical of $P$ acting by

$$
(\ell,x,\ell')\longmapsto
\bigl(\ell,\ x+\mu(\ell),\ \ell'-\mu^*(x)-\tfrac12\mu^*(\mu(\ell))\bigr)
$$

in the adelic coordinates of $L^+\oplus X_0\oplus L^-$. Fix a nontrivial additive character $\psi$ of $F\backslash\mathbb A_F$ and splitting characters for the unitary pair. Set

$$
W_0=\operatorname{Res}_{E/F}(Y\otimes_E X_0),\qquad
D=\operatorname{Res}_{E/F}(Y\otimes_E L^+),\qquad
D^-=\operatorname{Res}_{E/F}(Y\otimes_E L^-).
$$

Write $\langle\cdot,\cdot\rangle_{W_0}$ for the induced symplectic form on $W_0$. Choose an $F$-rational polarization $W_0=Z\oplus Z'$, so that $Z$ and $Z'$ are complementary Lagrangians. On the Heisenberg group $W_0(\mathbb A_F)\times\mathbb A_F$, use the law

$$
(w_1,t_1)(w_2,t_2)=\bigl(w_1+w_2,\ t_1+t_2+\tfrac12\langle w_1,w_2\rangle_{W_0}\bigr).
$$

Let $\rho_0$ be the right-translation Schrödinger representation for this polarization on $\mathcal S(Z(\mathbb A_F))$, where $\mathcal S$ denotes the Schwartz–Bruhat space. Its center acts by $\rho_0(0,t)=\psi(t)\,\mathrm{id}$, and for $z,z_0\in Z(\mathbb A_F)$ and $z'_0\in Z'(\mathbb A_F)$ its actions are

$$
(\rho_0(z_0,0)\phi_0)(z)=\phi_0(z+z_0),\qquad
(\rho_0(z'_0,0)\phi_0)(z)=\psi(\langle z,z'_0\rangle_{W_0})\phi_0(z).
$$

Realize the Weil representation $\omega$ of $\mathrm U(X)(\mathbb A_F)\times\mathrm U(Y)(\mathbb A_F)$ on $\mathcal S(Z(\mathbb A_F)\oplus D(\mathbb A_F))$ in the mixed model associated to the compatible polarization

$$
\operatorname{Res}_{E/F}(Y\otimes_E X)=(Z\oplus D)\oplus(Z'\oplus D^-).
$$

Use the trivial splitting on the unipotent radical of $P$ and the completed Schwartz tensor product at archimedean places. Then for $\phi_0\in\mathcal S(Z(\mathbb A_F))$, $\phi_1\in\mathcal S(D(\mathbb A_F))$, and $y\in D(\mathbb A_F)$,

$$
\bigl(\omega(n(\mu,0),1)(\phi_0\otimes\phi_1)\bigr)(\cdot,y)
=\bigl[\rho_0((1_Y\otimes\mu)y,0)\phi_0\bigr](\cdot)\,\phi_1(y),
$$

where $1$ is the identity of $\mathrm U(Y)(\mathbb A_F)$ and $1_Y\otimes\mu$ is the induced map from $D(\mathbb A_F)$ to $W_0(\mathbb A_F)$ with $1_Y$ the identity on $Y$. At $y=0$ the Heisenberg element on the right is the identity, so the action leaves evaluation on the zero slice unchanged.

## Depends on

- [Splitting characters and the Weil representation of unitary dual pairs](weil-representation-of-unitary-dual-pairs.md)
- [Stone–von Neumann theorem for Heisenberg groups over local fields](stone-von-neumann-theorem.md)

## Sources

- C. Wu, “Irreducibility of theta lifting for unitary groups,” [arXiv:1409.0770v1](https://arxiv.org/abs/1409.0770v1), §2.4, pp. 6–7, especially (2.16) (right-action parabolic coordinates and adjoints); §2.5, pp. 7–8, (2.18)–(2.19) and the computation preceding (2.18) (polarizations, Heisenberg action, trivial unipotent splitting, and archimedean completion); §3, Proposition 3.1, p. 11, (3.23)–(3.25) (zero-orbit evaluation). Published version: DOI 10.1016/j.jnt.2013.04.014.
