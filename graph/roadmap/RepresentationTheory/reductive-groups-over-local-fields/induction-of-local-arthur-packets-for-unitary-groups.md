# Induction of local Arthur packets for unitary groups

**Definition (KMSW, §1.6.4).** Let $F$ be a local field of characteristic zero, $E/F$ a quadratic étale $F$-algebra (a quadratic field extension or $F\times F$), and $N\ge 1$ an integer. Let $(G,\xi,z)$ be an extended pure inner twist of the quasi-split group $G^*=U_{E/F}(N)$, and let $\psi\in\Psi^+(G^*)$. Apply the Levi criterion of Definition 1.2.1 to the full Arthur parameter: $\psi$ is $(G,\xi)$-relevant if every Levi subgroup of ${}^LG^*$ containing $\psi(L_F\times\mathrm{SU}(2))$ is a Levi component of an $L$-parabolic whose corresponding parabolic in $G^*$ transfers to an $F$-parabolic of $G$.

The inducing data exist by §1.6.4, p. 87: take a standard parabolic $P^*$ of $G^*$ with Levi $M^*$, a bounded local Arthur parameter $\psi_M\in\Psi(M^*)$, and an exponent $\lambda$ in the open chamber of $P^*$ in $\mathfrak a_M^*=X_F(M^*)\otimes_{\mathbb Z}\mathbb R$. Here $X_F(M^*)$ is the group of $F$-rational algebraic characters of $M^*$, and $\Psi(M^*)$ is the bounded Arthur parameter set defined for the Levi in the same way as for $G^*$.

The exponent determines an unramified quasi-character of $M^*(F)$ and a corresponding Weil parameter $\varphi_\lambda:W_F\to Z(\widehat{M^*})\rtimes W_F\subset{}^LM^*$, where $Z(\widehat{M^*})$ is the center of the complex dual Levi and ${}^LM^*$ is its Weil-form $L$-group. Pull the central coordinate of $\varphi_\lambda$ back along the projection $L_F\times\mathrm{SU}(2)\to W_F$ and multiply $\psi_M$ by this coordinate. The data are chosen so that the resulting parameter gives $\psi$ up to dual-group conjugacy after composition with ${}^LM^*\hookrightarrow{}^LG^*$.

If $\psi$ is not $(G,\xi)$-relevant, define $\Pi_\psi(G,\xi)=\emptyset$. If $\psi$ is $(G,\xi)$-relevant, $P^*$ and $M^*$ transfer to a parabolic $P$ and its Levi $M$ in $G$. Choose a representative of the twist that induces an extended pure inner twist $(M,\xi_M,z_M)$ of $M^*$. The induced isomorphism on split centers identifies $X_F(M^*)$ with $X_F(M)$, so $\lambda$ lies in the open chamber of $P$ in the same space $\mathfrak a_M^*$ and defines an unramified quasi-character $\chi_\lambda$ of $M(F)$.

In the relevant case take the bounded Levi packet $\Pi_{\psi_M}(M,\xi_M)$ as input: it is a finite index set equipped with a map to isomorphism classes of irreducible unitary representations of $M(F)$. Write $\pi_M$ also for the representation attached to an entry and $I_P$ for normalized parabolic induction from $M(F)$ to $G(F)$. Define

$$
\Pi_\psi(G,\xi)=\{I_P(\pi_M\otimes\chi_\lambda):\pi_M\in\Pi_{\psi_M}(M,\xi_M)\}.
$$

The induced entries can be reducible or nonunitary. The resulting packet is independent of the inducing choice by Weyl-group invariance of the bounded Levi packet; for fixed $\psi$, it depends only on $(G,\xi)$, not on the extended pure refinement (§1.6.4, p. 87).

## Depends on

- [Local Arthur parameters for quasi-split unitary groups](local-arthur-parameters-for-quasi-split-unitary-groups.md), for bounded parameters and the larger parameter set.

## Sources

- T. Kaletha, A. Mínguez, S. W. Shin and P.-J. White, *Endoscopic classification of representations: inner forms of unitary groups*, arXiv:1409.3731v3, §0.2.2, p. 12 (quasi-split unitary groups); Definition 1.2.1, p. 55, and §0.4.2 (the Levi criterion and parabolic transfer); Theorem* 1.6.1(1), p. 80 (bounded packet input); and §1.6.4, pp. 86–87 (inducing data and their existence, the quasi-character twist, the empty and induced cases, and independence of choice).
