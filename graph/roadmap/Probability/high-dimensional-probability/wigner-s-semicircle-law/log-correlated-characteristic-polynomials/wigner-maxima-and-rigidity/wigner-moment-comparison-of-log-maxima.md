# Entry-moment comparison of smoothed Wigner log-characteristic maxima

Let $H_N$ and $M_N$ be [real symmetric Wigner matrices](subexponential-wigner-matrix-family.md) in the subexponential class, in dimensions $N\ge 2$. Write $\varphi_N=\exp(C_0(\log\log N)^2)$ as in (2.6) of Bourgade–Lopatto–Zeitouni. Assume the first three entry moments agree and the absolute difference of fourth moments is at most $K_1 N^{-2}\varphi_N^{-K_2}$, entry by entry in the upper triangle. Here $K_1,K_2\ge 0$ are fixed.

For a matrix $X$ let $m_X(w)=N^{-1}\sum_{j=1}^N(\lambda_j(X)-w)^{-1}$. Fix $0<r<2$, a height $x\in[N^{-1},1]$, and a nonempty deterministic set $J$ of at most $C_*N$ points $z=E+ix$ with $|E|<2-r$, for fixed $C_*>0$. The regularization in §5.1 is

$$
\widetilde\alpha_z(X)=N\log|-E-iN^{100}|-\operatorname{Im}\int_x^{N^{100}}N m_X(E+i\eta)\,d\eta
-N\int_{\mathbb R}\log|z-y|\,\rho_{\mathrm{sc}}(y)\,dy.
$$

Set $F_N(X)=(\log N)^{-2}\log\sum_{z\in J}\exp((\log N)\widetilde\alpha_z(X))$. If $S:\mathbb R\to\mathbb R$ is smooth and $\|S^{(j)}\|_\infty\le K_1$ for $0\le j\le 5$, then, for a constant $C=C(K_1)$ in the fixed bulk and tail setting and for $K_2>C$, uniformly in the stated heights,

$$
\bigl|\mathbb E S(F_N(H_N))-\mathbb E S(F_N(M_N))\bigr|\le C\varphi_N^{-K_2/2}.
$$

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Semicircle density](../../semicircle-pdfreal.md)
- [Stieltjes transform and inversion](../../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Proof depends on

- [Resolvent, Schur complement and Ward identity](../../local-laws-and-rigidity/resolvent-schur-complement-and-ward-identity.md)

## Expansion

- Prove that for a Wigner matrix $H$ with resolvent $G(z)=(H-z)^{-1}$, Stieltjes transform $m_N$ and $\varphi=\exp(C_0(\log\log N)^2)$, there is $c>0$ with $\mathbb P\bigl(\exists z\in\mathbb H:|m_N(z)-m_{\mathrm{sc}}(z)|\ge\varphi/(N\eta)\bigr)\le c^{-1}e^{-\varphi^c}$ (used without proof in Bourgade, Lopatto and Zeitouni, 2025, Theorem 2.2, (2.7), p. 175, citing L. Erdős, H.-T. Yau and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*, Adv. Math. 229 (2012), 1435–1515, Theorems 2.1–2.2, and F. Benaych-Georges and A. Knowles, *Local semicircle law for Wigner matrices*, Panor. Synthèses 53 (2017), Section 10).
- Prove that there is $c>0$ with $\mathbb P\bigl(\exists z\in\mathbb H:\max_{i,j}|G_{ij}(z)-\delta_{ij}m_{\mathrm{sc}}(z)|\ge\varphi\sqrt{\operatorname{Im}m_{\mathrm{sc}}(z)/(N\eta)}+\varphi/(N\eta)\bigr)\le c^{-1}e^{-\varphi^c}$ (used without proof in Bourgade, Lopatto and Zeitouni, 2025, Theorem 2.2, (2.8), p. 175, citing L. Erdős, H.-T. Yau and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*, Adv. Math. 229 (2012), 1435–1515, Theorems 2.1–2.2, and F. Benaych-Georges and A. Knowles, *Local semicircle law for Wigner matrices*, Panor. Synthèses 53 (2017), Section 10).
- Prove that there is $c>0$ with $\mathbb P\bigl(\exists k:|\lambda_k-\gamma_k|\ge\varphi\hat k^{-1/3}N^{-2/3}\bigr)\le c^{-1}e^{-\varphi^c}$, where $\hat k=\min(k,N+1-k)$ and $\gamma_k$ are the semicircle quantiles (used without proof in Bourgade, Lopatto and Zeitouni, 2025, Theorem 2.2, (2.9), p. 175, citing L. Erdős, H.-T. Yau and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*, Adv. Math. 229 (2012), 1435–1515, Theorems 2.1–2.2).
- Define, for $r>0$, $x\in[N^{-1},1]$ and points $z_i=E_i+ix$ with $|E_i|<2-r$ indexed by $i\in J$, $|J|\le CN$, the unregularized field $\alpha_i=\sum_j\log|z_i-\lambda_j|-N\int\log|z_i-\lambda|\,\rho_{\mathrm{sc}}(\lambda)\,d\lambda$, and write $\tilde\alpha_i=\widetilde\alpha_{z_i}$ for the regularization of the statement (Bourgade, Lopatto and Zeitouni, 2025, §5.1, (5.3), pp. 200–201).
- Prove that there is $C(r)>0$ such that $\mathbb P\bigl(\lVert\alpha-\tilde\alpha\rVert_\infty>CN^{-10}\bigr)\le CN^{-D}$ uniformly in $x\in[N^{-1},1]$ and in the points $z_i$ (Bourgade, Lopatto and Zeitouni, 2025, Lemma 5.1, p. 201).
- Define $F(w)=\delta^{-1}\log\sum_{i\in J}\exp(\delta\nu w_i)$ for $w\in\mathbb R^{J}$, with $\delta=(\log N)^2$ and $\nu=1/\log N$, and $F_N(X)=F(\tilde\alpha(X))$ (Bourgade, Lopatto and Zeitouni, 2025, §5.1, p. 201).
- Prove that $\bigl|\max_{i\in J}\nu w_i-F(w)\bigr|<2\log N/\delta$ for every $w\in\mathbb R^J$ (stated without proof in Bourgade, Lopatto and Zeitouni, 2025, Lemma 5.2, p. 201).
- Define, for $w\in[0,1]$, a matrix $M=(m_{ij})$ and indices $a,b$, the matrix $\Theta^{(a,b)}_wM$ that agrees with $M$ except that its $(a,b)$ and $(b,a)$ entries are $wm_{ab}$, and $\Theta^{(a,b)}_wG(z)=(\Theta^{(a,b)}_wM-z)^{-1}$ (Bourgade, Lopatto and Zeitouni, 2025, Definition 5.3, pp. 201–202).
- Prove that there is $C(D,r)>0$ with $\mathbb P\bigl(\sup_{w\in[0,1]}\sup_{a,b,i}|\Theta^{(a,b)}_wG_{ii}(z)|>C\varphi^{10}\bigr)\le CN^{-D}$ for all $x\in[N^{-1},1]$ and $z\in\mathcal L_{r,x}=\{E+ix:|E|<2-r\}$ (used without proof in Bourgade, Lopatto and Zeitouni, 2025, Lemma 5.4, (5.10), p. 202, citing B. Landon, P. Lopatto and J. Marcinek, *Comparison theorem for some extremal eigenvalue statistics*, Ann. Probab. 48 (2020), 2894–2919, (4.54)).
- Prove that there is $C(D,r)>0$ with $\mathbb P\bigl(\sup_{w}\sup_{1\le k\le5}\sup_{a,b,c,d}|\partial^k_{ab}\tilde\alpha_i(\Theta^{(c,d)}_wH)|>C\varphi^{11k}\bigr)\le CN^{-D}$ for all $x\in[N^{-1},1]$ (Bourgade, Lopatto and Zeitouni, 2025, Lemma 5.5, (5.11), p. 202).
- Prove that $\sup_{w}\sup_{1\le k\le5}\sup_{a,b,c,d}|\partial^k_{ab}\tilde\alpha_i(\Theta^{(c,d)}_wH)|\le CN^C$ almost surely (Bourgade, Lopatto and Zeitouni, 2025, Lemma 5.5, (5.12), p. 202).
- Prove that for every $d\in\mathbb N$ there is $C(d)$ with $\sum_{j_1,\ldots,j_d}|\partial_{j_1}\cdots\partial_{j_d}F(w)|\le C\delta^{d-1}$ (used without proof in Bourgade, Lopatto and Zeitouni, 2025, proof of Lemma 5.6, (5.19), p. 203, citing B. Landon, P. Lopatto and J. Marcinek, *Comparison theorem for some extremal eigenvalue statistics*, Ann. Probab. 48 (2020), 2894–2919, Lemma 3.4).
- Prove that there is $C(D,r)>0$ with $\mathbb P\bigl(\sup_{1\le k\le5}\sup_{a,b,c,d}\sup_w|\partial^k_{ab}F(\tilde\alpha(\Theta^{(c,d)}_wH))|>C\varphi^{12k}\bigr)\le CN^{-D}$ (Bourgade, Lopatto and Zeitouni, 2025, Lemma 5.6, (5.17), p. 203).
- Prove that $\sup_{1\le k\le5}\sup_{a,b,c,d}\sup_w|\partial^k_{ab}F(\tilde\alpha(\Theta^{(c,d)}_wH))|\le CN^C$ almost surely (Bourgade, Lopatto and Zeitouni, 2025, Lemma 5.6, (5.18), p. 203).
- Define, for Wigner matrices $H$ and $M$ and a bijection $\psi$ from $\{(i,j):1\le i\le j\le N\}$ onto $\{1,\ldots,N(N+1)/2\}$, the interpolating matrices $H^\gamma$ with $H^\gamma_{ij}=H_{ij}$ if $\psi(i,j)\le\gamma$ and $H^\gamma_{ij}=m_{ij}$ otherwise (Bourgade, Lopatto and Zeitouni, 2025, proof of Theorem 5.7, (5.21)–(5.22), p. 203).
- Prove that if $\mathbb E[H_{11}^k]=\mathbb E[m_{11}^k]$ for $k\le3$, then for $T=S\circ F\circ\tilde\alpha$ and $\psi(i,j)=\gamma$ the difference $\mathbb E[T(H^\gamma)]-\mathbb E[T(H^{\gamma-1})]$ equals $\tfrac1{4!}\mathbb E[\partial^4_{ij}T(\Theta^{(i,j)}_0H^\gamma)]\,\mathbb E[H_{ij}^4-m_{ij}^4]$ plus the two fifth-order Taylor remainders (Bourgade, Lopatto and Zeitouni, 2025, proof of Theorem 5.7, (5.25), p. 204).
- Prove that each fifth-order Taylor remainder obeys the bound $CK_1N^{-2}\varphi^{50-K_2}$ of the fourth-order term up to an extra factor $N^{-1/2}$ from the fifth entry power (stated without proof in Bourgade, Lopatto and Zeitouni, 2025, proof of Theorem 5.7, p. 204).

## Remarks

The [Tao–Vu four-moment theorem](../../dyson-bm-bulk-and-edge-universality/tao-vu-four-moment-theorem.md) concerns a different observable, a fixed number of individual eigenvalues, rather than this smoothed log-determinant maximum.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), §5.1, (5.1)–(5.9) and Theorem 5.7, pp. 200–205. The proof uses matching at the current upper-triangular position $(i,j)$ in (5.21)–(5.22). See §6, (6.4) and (6.8), for the maximum comparisons after undoing the regularization.
