# Persistence of nonzero global theta lifts in a unitary Witt tower

**Lemma (Wu, §3, Proposition 3.1, symmetric version).** Let $E/F$ be a quadratic extension of number fields, with rings of adeles $\mathbb A_E$ and $\mathbb A_F$ and associated quadratic Hecke character $\varepsilon_{E/F}$ of $\mathbb A_F^\times/F^\times$. Let $U_n$ be a nondegenerate skew-Hermitian space of dimension $n$ over $E$. Let $V_0$ be a nondegenerate anisotropic Hermitian space of dimension $m_0$ over $E$, and for each integer $j\ge 0$ let $V_j=V_0\oplus\mathbb H^j$, the orthogonal sum of $V_0$ and $j$ copies of a Hermitian hyperbolic plane $\mathbb H$. Write $\mathrm U(W)$ for the isometry group of a Hermitian or skew-Hermitian space $W$.

Fix a nontrivial additive character $\psi$ of $\mathbb A_F/F$ and Hecke characters $\chi_U,\chi_V$ of $\mathbb A_E^\times/E^\times$ with $\chi_U|_{\mathbb A_F^\times}=\varepsilon_{E/F}^{n}$ and $\chi_V|_{\mathbb A_F^\times}=\varepsilon_{E/F}^{m_0}$. Use the same triple $(\psi,\chi_U,\chi_V)$ at every stage: $\chi_U$ gives the splitting over $\mathrm U(V_j)$ and $\chi_V$ over $\mathrm U(U_n)$. This choice is valid throughout the tower because $\dim_E V_j=m_0+2j$.

Let $\pi$ be an irreducible cuspidal automorphic representation of $\mathrm U(U_n)(\mathbb A_F)$, and let $\Theta_{n,j}(\pi)$ denote its global theta lift to $\mathrm U(V_j)(\mathbb A_F)$ with those data. For every integer $r\ge 0$ and every integer $a\ge 1$, if $\Theta_{n,r}(\pi)\ne 0$, then $\Theta_{n,r+a}(\pi)\ne 0$.

**Proof.** Write $\theta_{n,j}(\varphi,f)$ for the theta lift formed from a Schwartz vector $\varphi$ at stage $j$ and a cusp form $f\in\pi$. The nonzero lift at stage $r$ contains such a function $\theta_{n,r}(\varphi',f)\ne 0$, since these functions span the lift. In the mixed model at stage $r+a$, take $\varphi=\varphi'\otimes\varphi''$, where $\varphi''$ is a Schwartz function on the added variables $U_n^{\oplus a}\otimes_E\mathbb A_E$ with $\varphi''(0)=1$. Let $Q_a$ be the parabolic of $\mathrm U(V_{r+a})$ stabilizing the $a$-dimensional isotropic summand used in this model, and write $\operatorname{CT}_{Q_a}$ for the constant term along its unipotent radical. In the symmetric form of Wu's (3.2), restriction to the embedded $\mathrm U(V_r)(\mathbb A_F)$ gives

$$
\left.\operatorname{CT}_{Q_a}\theta_{n,r+a}(\varphi,f)\right|_{\mathrm U(V_r)(\mathbb A_F)}
=\theta_{n,r}(\varphi(\cdot,0),f)
=\theta_{n,r}(\varphi',f).
$$

The right-hand side is nonzero. The higher theta function cannot vanish identically, since its constant term would then be zero.

## Depends on

- [Global theta lifts of cusp forms](global-theta-lifts.md), for the global lift and its spanning theta functions

## Proof depends on

- [Constant terms of theta lifts for unitary groups](constant-terms-of-theta-lifts.md), for the constant-term identity in the mixed model

## Sources

- C. Wu, “Irreducibility of theta lifting for unitary groups,” arXiv:1409.0770v1, §3, equation (3.1) and the discussion preceding Proposition 3.1 for the lifts and fixed splitting data in the tower; Proposition 3.1, equations (3.2)–(3.3) and the symmetric version immediately after (3.4), for restriction of the constant term to the lower stage.
- W. T. Gan, Y. Qiu and S. Takeda, “The regularized Siegel-Weil formula (the second term identity) and the Rallis inner product formula,” Invent. Math. 198 (2014), 739–831, arXiv:1207.4709v3, §§11.1–11.2 for the dimensions, splitting characters, and notation for the global theta lifts.
