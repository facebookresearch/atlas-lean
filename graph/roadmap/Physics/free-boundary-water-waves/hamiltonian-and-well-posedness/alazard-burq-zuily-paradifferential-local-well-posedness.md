# Alazard–Burq–Zuily paradifferential local well-posedness for gravity water waves

The $d$-dimensional gravity water-wave Cauchy problem is locally well-posed in low-regularity Sobolev spaces requiring only $H^{s+1/2}$ free surfaces ($s > 1 + d/2$, corresponding to $C^{3/2+\varepsilon}$ surfaces with Lipschitz velocities) under the Rayleigh–Taylor sign condition and bottom separation.

**Theorem (Alazard–Burq–Zuily, Theorem 1.2).** Let $d \ge 1$, $g > 0$, $\sigma = 0$, and $s > 1 + d/2$. Let $O \subseteq \mathbb{R}^d \times \mathbb{R}$ be a connected open fluid container (arbitrary rough bottom $\Gamma = \partial O$, or infinite depth $O = \mathbb{R}^d \times \mathbb{R}$), and suppose initial data $(\eta_0, \psi_0)$ satisfy:

1. $(\eta_0, \psi_0) \in H^{s+1/2}(\mathbb{R}^d) \times H^{s+1/2}(\mathbb{R}^d)$ and $(V_0, B_0) \in H^s(\mathbb{R}^d) \times H^s(\mathbb{R}^d)$;
2. there exists $h > 0$ such that the fluid strip $\{(x, y) : \eta_0(x) - h < y < \eta_0(x)\}$ lies inside $\Omega(0) = \{(x, y) \in O : y < \eta_0(x)\}$;
3. there exists $c > 0$ such that the initial Taylor coefficient satisfies $a_0(x) \ge c$ for all $x \in \mathbb{R}^d$.

Then there exists $T > 0$ such that the Zakharov–Craig–Sulem gravity water-wave Cauchy problem has a unique solution $(\eta, \psi) \in C^0([0, T]; H^{s+1/2}(\mathbb{R}^d) \times H^{s+1/2}(\mathbb{R}^d))$ with $(V, B) \in C^0([0, T]; H^s(\mathbb{R}^d) \times H^s(\mathbb{R}^d))$, satisfying the strip-separation condition with depth $h/2$ and the Taylor sign condition $a(t, x) \ge c/2$ for all $(t, x) \in [0, T] \times \mathbb{R}^d$.

## Depends on

- [Paralinearization of the Dirichlet–Neumann operator and water-wave system](paralinearization-of-dirichlet-neumann-and-water-waves.md)
- [Rayleigh–Taylor sign condition for gravity water waves](rayleigh-taylor-sign-condition-for-gravity-waves.md)

## Proof depends on

- [Paralinearization of the Dirichlet–Neumann operator and water-wave system](paralinearization-of-dirichlet-neumann-and-water-waves.md)
- [Rayleigh–Taylor sign condition for gravity water waves](rayleigh-taylor-sign-condition-for-gravity-waves.md)

## Expansion

A complete expansion splits this result into: (1) elliptic regularity estimates for the straightened Laplace problem in $H^{s+1/2}$ domains with rough bottom; (2) symbolic paralinearization of $G(\eta)\psi$ and the dynamic equation; (3) symbolic paradifferential symmetrizer construction and a priori $H^s$ energy estimates for $(\partial_t + T_V \cdot \nabla + \mathrm{i} T_\gamma) u = f$; (4) contraction estimates for the difference of two solutions in lower-order spaces (uniqueness); and (5) regularized existence and strong $C^0([0, T]; H^s)$ continuity via Bona–Smith approximation.

- Define, for a solution $(\eta,\psi)$ on $[0,T]$ with velocity potential $\varphi$ and pressure $P$, the traces $B=\partial_y\varphi|_{y=\eta}$, $V=\nabla_x\varphi|_{y=\eta}$ and $a=-\partial_yP|_{y=\eta}$, and $M_s(T)=\sup_{\tau\in[0,T]}\|(\psi,B,V,\eta)(\tau)\|_{H^{s+\frac12}\times H^s\times H^s\times H^{s+\frac12}}$ with $M_{s,0}$ the same norm at $\tau=0$ (Alazard, Burq and Zuily, 2014, arXiv:1212.0626v2, Sections 1.3 and 1.4, p. 4, (4.3), p. 30, and (4.6), p. 31).
- Prove that for $d\ge1$, $s>\frac12+\frac d2$ and $\frac12\le\sigma\le s+\frac12$ there is a non-decreasing $F:\mathbb R_+\to\mathbb R_+$ such that, for a fluid domain satisfying the strip condition (1.2), every $\eta\in H^{s+\frac12}(\mathbb R^d)$ and every $f\in H^\sigma(\mathbb R^d)$, $G(\eta)f\in H^{\sigma-1}(\mathbb R^d)$ and $\|G(\eta)f\|_{H^{\sigma-1}}\le F(\|\eta\|_{H^{s+\frac12}})\|f\|_{H^\sigma}$ (Alazard, Burq and Zuily, 2014, arXiv:1212.0626v2, Section 3.2, Theorem 3.12, p. 23, proved in Section 3.3.2, p. 29).
- Prove that for $d\ge1$, $s>\frac12+\frac d2$, $\frac12\le\sigma\le s$ and $0<\varepsilon\le\frac12$ with $\varepsilon<s-\frac12-\frac d2$, and $\lambda(x,\xi)=\sqrt{(1+|\nabla\eta(x)|^2)|\xi|^2-(\nabla\eta(x)\cdot\xi)^2}$, there is a non-decreasing $F$ such that $R(\eta)f=G(\eta)f-T_\lambda f$ satisfies $\|R(\eta)f\|_{H^{\sigma-1+\varepsilon}}\le F(\|\eta\|_{H^{s+\frac12}})\|f\|_{H^\sigma}$ (Alazard, Burq and Zuily, 2014, arXiv:1212.0626v2, Section 3.2, Proposition 3.13, p. 24, proved in Section 3.3.3, pp. 29–30).
- Prove that for $d\ge1$ and $s>1+\frac d2$, if the strip condition holds with some $h>0$ for all $t\in[0,T]$ and $a(t,x)\ge c_0>0$ for all $t\in[0,T]$ and $x$, then there is a non-decreasing $F$ such that every smooth solution $(\eta,\psi)$ on $[0,T]$ with $T\in(0,1]$ satisfies $M_s(T)\le F\bigl(F(M_{s,0})+TF(M_s(T))\bigr)$ (Alazard, Burq and Zuily, 2014, arXiv:1212.0626v2, Section 4, Proposition 4.1 and its proof, pp. 31–43).
- Prove that if $(\eta_j,\psi_j)$, $j=1,2$, are solutions on $[0,T_0]$ with $(\eta_j,\psi_j,V_j,B_j)\in C^0([0,T_0];H^{s+\frac12}\times H^{s+\frac12}\times H^s\times H^s)$, $s>1+\frac d2$, the strip condition holds and $a_j\ge c>0$, then with $M_j=\sup_t\|(\eta_j,\psi_j,V_j,B_j)(t)\|$ in that norm there is a non-decreasing $K$ such that $\|(\eta,\psi,V,B)\|_{L^\infty((0,T);H^{s-\frac12}\times H^{s-\frac12}\times H^{s-1}\times H^{s-1})}\le K(M_1,M_2)\|(\eta,\psi,V,B)|_{t=0}\|_{H^{s-\frac12}\times H^{s-\frac12}\times H^{s-1}\times H^{s-1}}$ for the differences $\eta=\eta_1-\eta_2$, $\psi=\psi_1-\psi_2$, $V=V_1-V_2$, $B=B_1-B_2$ (Alazard, Burq and Zuily, 2014, arXiv:1212.0626v2, Section 5, Theorem 5.1 and its proof, pp. 43–55).
- Prove that for every $s_0>0$ there is $N>0$ such that for initial data $(\eta_0,\psi_0)\in H^{s_0+N}(\mathbb R^d)^2$ with initial Taylor coefficient bounded below by $a_0>0$ there are $T>0$ and a solution $(\eta,\psi)\in C^1([0,T];H^{s_0}(\mathbb R^d))^2$ with $(\eta(0),\psi(0))=(\eta_0,\psi_0)$ and $a\ge a_0/2$ (stated without proof in Alazard, Burq and Zuily, 2014, arXiv:1212.0626v2, Section 6, Proposition 6.1 and its proof, pp. 55–58).
- Prove that the smooth solutions with mollified data $(J_\varepsilon\eta_0,J_\varepsilon\psi_0)$ exist on a time interval $[0,T_0]$ independent of $\varepsilon\in(0,1]$, with $M_s^\varepsilon(T_0)$ bounded uniformly in $\varepsilon$ (stated without proof in Alazard, Burq and Zuily, 2014, arXiv:1212.0626v2, Section 6, p. 55).
- Prove that these solutions $(\eta^\varepsilon,\psi^\varepsilon,B^\varepsilon,V^\varepsilon)$ form a Cauchy family in $L^\infty([0,T_0];H^{s-\frac12}\times H^{s-\frac12}\times H^{s-1}\times H^{s-1})$ whose limit solves the water-wave system with the initial data $(\eta_0,\psi_0)$ (stated without proof in Alazard, Burq and Zuily, 2014, arXiv:1212.0626v2, Section 6, p. 55).
- Prove that this limit satisfies $(\eta,\psi)\in C^0([0,T_0];H^{s+\frac12}\times H^{s+\frac12})$ and $(V,B)\in C^0([0,T_0];H^s\times H^s)$ (stated without proof in Alazard, Burq and Zuily, 2014, arXiv:1212.0626v2, Section 6, p. 55).
- Prove that along these solutions the Taylor coefficient stays bounded below by $c/2$ and the strip condition holds with $h/2$ on $[0,T_0]$ for $T_0$ small enough (stated without proof in Alazard, Burq and Zuily, 2014, arXiv:1212.0626v2, Section 6, p. 55, and Remark 4.2, p. 31).

## Sources

- T. Alazard, N. Burq, and C. Zuily, *On the Cauchy problem for gravity water waves*, Invent. Math. 198(1) (2014), 71–163, Theorem 1.2, [DOI:10.1007/s00222-014-0498-z](https://doi.org/10.1007/s00222-014-0498-z).
- D. Lannes, *The Water Waves Problem: Mathematical Analysis and Asymptotics*, AMS (2013), Chapter 4, [DOI:10.1090/surv/188](https://doi.org/10.1090/surv/188).
- T. Alazard, N. Burq, and C. Zuily, *On the Cauchy problem for gravity water waves*, arXiv:1212.0626v2 (2014), read; published as Invent. Math. 198(1) (2014), 71–163.
