# Pairing for induced local Arthur packets of unitary groups

**Definition (KMSW, §1.6.4, (1.6.4)).** Let $F$ be a local field of characteristic zero, $E/F$ a quadratic étale $F$-algebra (a quadratic field extension or $F\times F$), and $N\ge 1$ an integer. Let $(G,\xi,z)$ be an extended pure inner twist of the quasi-split group $G^*=U_{E/F}(N)$, and suppose $\psi\in\Psi^+(G^*)$ is $(G,\xi)$-relevant in the sense of the induction construction. Take a standard parabolic $P^*$ with Levi $M^*$ that transfers to $P=MN_P$ in $G$, with Levi $M$ and unipotent radical $N_P$. Choose the twist to induce $(M,\xi_M,z_M)$ on the Levi. Suppose $\psi$ is obtained from a bounded Arthur parameter $\psi_M\in\Psi(M^*)$ by the central Weil twist attached to a real exponent $\lambda$ in the open chamber of $P$, in $\mathfrak a_M^*=X_F(M^*)\otimes_{\mathbb Z}\mathbb R$, where $X_F(M^*)$ denotes the $F$-rational algebraic characters of $M^*$. An entry of the induced packet has the form $\pi=I_P(\pi_M\otimes\chi_\lambda)$, with $\pi_M$ in the bounded Levi packet, $\chi_\lambda$ the unramified quasi-character of $M(F)$ determined by $\lambda$, and $I_P$ normalized parabolic induction to $G(F)$.

Write $\Gamma=\mathrm{Gal}(\overline F/F)$, where $\overline F$ is an algebraic closure of $F$. For a parameter $\eta$ of a connected reductive group $H$ over $F$, let $S_\eta$ be its centralizer in the complex dual group $\widehat H$, put $S_\eta^{\mathrm{rad}}=(S_\eta\cap\widehat H_{\mathrm{der}})^\circ$ (the identity component of the intersection with the derived subgroup), and let $S_\eta^\natural=S_\eta/S_\eta^{\mathrm{rad}}$. The Galois-fixed dual center $Z(\widehat H)^\Gamma$ lies in the center of $S_\eta$ and maps centrally into $S_\eta^\natural$ under the quotient. Write $\mathrm{Irr}(S_\eta^\natural,\chi)$ for the irreducible characters with prescribed central character $\chi$ along this map. Take as inputs the two twist characters $\chi_z$ of $Z(\widehat{G^*})^\Gamma$ and $\chi_{z_M}$ of $Z(\widehat{M^*})^\Gamma$, together with the bounded Levi packet character $\langle -,\pi_M\rangle_{\xi_M,z_M}\in\mathrm{Irr}(S_{\psi_M}^\natural,\chi_{z_M})$.

For these inducing data with $\lambda$ in the open chamber, the dual Levi inclusion identifies $S_\psi$ with $S_{\psi_M}$. Inside this common centralizer the fixed dual centers satisfy

$$
S_\psi^\circ Z(\widehat{G^*})^\Gamma=S_{\psi_M}^\circ Z(\widehat{M^*})^\Gamma,
$$

and the corresponding product with the radical subgroup is

$$
D:=S_\psi^{\mathrm{rad}}Z(\widehat{G^*})^\Gamma=S_{\psi_M}^{\mathrm{rad}}Z(\widehat{M^*})^\Gamma.
$$

By $(G,\xi)$-relevance of $\psi$, the character $\chi_z$ is trivial on $S_\psi^{\mathrm{rad}}\cap Z(\widehat{G^*})^\Gamma$. Thus it has a unique extension $\widetilde\chi_z$ to $D$ that is trivial on $S_\psi^{\mathrm{rad}}$. Define $\chi_{z,M}$ as the restriction of $\widetilde\chi_z$ to $Z(\widehat{M^*})^\Gamma$, which is a subgroup of $D$ by the displayed equality. The character $\chi_{z_M}$ of the induced Levi twist agrees with $\chi_z$ on $Z(\widehat{G^*})^\Gamma$ and extends to $D$ trivially on $S_\psi^{\mathrm{rad}}$. By uniqueness this extension is $\widetilde\chi_z$, so $\chi_{z,M}=\chi_{z_M}$.

Pullback along the two quotient maps identifies

$$
\mathrm{Irr}(S_\psi^\natural,\chi_z)=\mathrm{Irr}(S_{\psi_M}^\natural,\chi_{z,M}),
$$

since both sets describe irreducible representations of the common centralizer on which $D$ acts by the scalar character $\widetilde\chi_z$. Define $\langle -,\pi\rangle_{\xi,z}$ to be the character in $\mathrm{Irr}(S_\psi^\natural,\chi_z)$ corresponding under this identification to the given Levi character $\langle -,\pi_M\rangle_{\xi_M,z_M}$.

## Depends on

- [Induction of local Arthur packets for unitary groups](induction-of-local-arthur-packets-for-unitary-groups.md), for relevance, the induced entry, and its Levi datum.

## Sources

- T. Kaletha, A. Mínguez, S. W. Shin and P.-J. White, *Endoscopic classification of representations: inner forms of unitary groups*, arXiv:1409.3731v3, §0.2.2, p. 12 (quasi-split unitary groups); §1.2.1, pp. 54–56, and §1.6.1, p. 80 (centralizers, their quotients, and the prescribed central character); and §1.6.4, pp. 87–88 (relevant inducing data, (1.6.3), the application of Lemmas 1.2.2 and 0.4.13 and the character comparison preceding (1.6.4), and the pairing defined after (1.6.4)).
