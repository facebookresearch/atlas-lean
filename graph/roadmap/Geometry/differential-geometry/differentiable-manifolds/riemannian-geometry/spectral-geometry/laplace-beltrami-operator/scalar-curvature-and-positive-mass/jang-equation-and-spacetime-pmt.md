# Jang equation and the Schoen–Yau spacetime positive mass theorem

Solving the quasilinear Jang equation on an asymptotically flat initial data set $(M^n, g, k)$ ($3 \le n \le 7$) obeying the dominant energy condition $\mu \ge |J|_g$ reduces the non-spin positive energy theorem $E \ge 0$ to the Riemannian positive mass theorem via blow-up along apparent horizons, and MOTS analysis establishes the full inequality $E \ge |P|$.

Let $(M^n, g, k)$ ($3 \le n \le 7$; originally $n = 3$ in Schoen–Yau 1981) be a complete smooth asymptotically flat initial data set of decay order $\tau > (n - 2)/2$ with symmetric $(0, 2)$-tensor $k_{ij} = O(r^{-\tau - 1})$ and matter densities $2\mu = R_g + (\operatorname{tr}_g k)^2 - |k|_g^2$ and $J = \operatorname{div}_g\bigl(k - (\operatorname{tr}_g k) g\bigr)$ satisfying $(\mu, J) \in L^1(M)$ and the **dominant energy condition** $\mu \ge |J|_g$ pointwise on $M^n$, without assuming that $M^n$ is spin.

1. (**The Jang equation.**) For a smooth function $f : U \subseteq M^n \to \mathbb{R}$, equip the graph $\Gamma_f = \{(x, f(x)) : x \in U\} \subset M^n \times \mathbb{R}$ with the induced Riemannian metric $\bar g_{ij} = g_{ij} + f_i f_j$. The **Jang equation** prescribes the mean curvature of $\Gamma_f$ in $(M^n \times \mathbb{R}, g + dt^2)$ to equal the trace of the vertical extension of $k$ along $\Gamma_f$:

$$\sum_{i, j = 1}^n \left(g^{ij} - \frac{f^i f^j}{1 + |\nabla f|^2}\right)\left(\frac{\nabla_i \nabla_j f}{\sqrt{1 + |\nabla f|^2}} - k_{ij}\right) = 0.$$

2. (**Positive energy via Jang reduction and full spacetime PMT.**) Passing to capillary regularizations $H(\Gamma_{f_t}) - \operatorname{tr}_{\Gamma_{f_t}}(k) = t f_t$ ($t \to 0^+$), the graphs $\Gamma_{f_t}$ converge away from closed marginally outer/inner trapped hypersurfaces (apparent horizons, $H_\Sigma \pm \operatorname{tr}_\Sigma k = 0$) to a smooth complete manifold $(\tilde M^n, \bar g)$ with asymptotically flat and asymptotically cylindrical ends whose scalar curvature obeys the Schoen–Yau divergence inequality. Conformally deforming $(\tilde M^n, \bar g)$ to nonnegative scalar curvature without increasing the ADM energy and applying the Riemannian positive mass theorem proves the **positive energy theorem** $E \ge 0$ for every end (Schoen–Yau 1981 for $n = 3$; Eichmair 2013 for $3 \le n \le 7$). Combining marginally outer trapped hypersurface (MOTS) existence and regularity with the dominant energy condition yields the full non-spin **spacetime positive mass theorem** (Eichmair–Huang–Lee–Schoen 2016)

$$E \ge |P| \ge 0 \qquad (3 \le n \le 7).$$

## Depends on

- [Asymptotically flat manifolds and ADM mass](../../../../../../../Physics/relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)
- [Riemannian positive mass theorem (Schoen–Yau)](../../../../../../../Physics/relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/riemannian-positive-mass-theorem.md)
- [Spacetime positive mass theorem via Witten's Dirac spinors](../../../../../../../Physics/relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/witten-spinor-proof-of-positive-mass.md)
- [Schoen–Yau minimal hypersurface descent and positive scalar curvature obstruction on tori](schoen-yau-torus-psc-obstruction.md)

## Proof depends on

- [Riemannian positive mass theorem (Schoen–Yau)](../../../../../../../Physics/relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/riemannian-positive-mass-theorem.md)
- [Bartnik's coordinate invariance of the ADM mass](../../../../../../../Physics/relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/bartnik-coordinate-invariance-of-adm-mass.md)
- [Schoen–Yau minimal hypersurface descent and positive scalar curvature obstruction on tori](schoen-yau-torus-psc-obstruction.md)

## Expansion

- Prove that for every asymptotically flat initial data set of type $(p,q,q_0,\alpha)$ with $\mu\ge|J|_g$ and every $\varepsilon>0$ there are asymptotically flat initial data of the same type on $M$ with harmonic asymptotics, satisfying the strict dominant energy condition $\bar\mu>|\bar J|_{\bar g}$, whose energy and linear momentum differ from $E$ and $P$ by less than $\varepsilon$ (Eichmair, Huang, Lee and Schoen, 2016, Theorem 18 and its proof, §6, pp. 108–119).
- Prove that for initial data with harmonic asymptotics, $P=(0,\dots,0,-|P|)$ and $E<|P|$, the coordinate plane satisfies $\theta^+_{\{x^n=\Lambda\}}>0$ with respect to the upward unit normal for all large $\Lambda$ (Eichmair, Huang, Lee and Schoen, 2016, Lemma 5 and its proof, p. 92).
- Prove that in that situation $\theta^+_{\{x^n=-\Lambda\}}<0$ with respect to the upward unit normal for all large $\Lambda$ (stated without proof in Eichmair, Huang, Lee and Schoen, 2016, Lemma 5 and its proof, p. 92).
- Prove that in that situation, for every large $\rho$ and every $h\in[-\Lambda,\Lambda]$, the part $C_{\rho,\Lambda}$ of the region inside the vertical coordinate cylinder of radius $\rho$ between the planes $x^n=\pm\Lambda$ contains a stable $C^{3,\alpha}$ MOTS $\Sigma_{\rho,h}$ with boundary $\Gamma_{\rho,h}=\{|x'|=\rho,\ x^n=h\}$, meeting the cylinder transversely, each a $\lambda$-minimizing boundary in $C_{\rho,2\Lambda}$ with $\lambda$ depending only on $|k|_{C^0}$, and ordered so that $\Sigma_{\rho,h_1}$ lies strictly below $\Sigma_{\rho,h_2}$ for $h_1<h_2$ (stated without proof in Eichmair, Huang, Lee and Schoen, 2016, Lemma 6 and its proof, pp. 93–94).
- Prove that for $\rho_j\to\infty$ and $h_j\in[-\Lambda,\Lambda]$ a subsequence of $\Sigma_{\rho_j,h_j}$ converges in $C^{3,\alpha}$ on compact sets to a complete properly embedded $C^{3,\alpha}$ MOTS $\Sigma_\infty$ (stated without proof in Eichmair, Huang, Lee and Schoen, 2016, Lemma 8 and its proof, p. 95).
- Prove that this $\Sigma_\infty$ lies between the planes $x^n=\pm\Lambda$ (Eichmair, Huang, Lee and Schoen, 2016, Lemma 8 and its proof, p. 95).
- Prove that outside a compact set this $\Sigma_\infty$ is the graph $x^n=c+O^{3,\alpha}(|x'|^{3-n})$ for a constant $c\in[-\Lambda,\Lambda]$ (stated without proof in Eichmair, Huang, Lee and Schoen, 2016, Lemma 8 and its proof, pp. 95–96).
- Prove that $\int_{\Sigma_\infty}(|\nabla v|^2+Q_{\Sigma_\infty}v^2)\,d\mathcal H^{n-1}\ge0$ for every $v\in W^{1,2}_{(3-n)/2}(\Sigma_\infty)$ (stated without proof in Eichmair, Huang, Lee and Schoen, 2016, Lemma 10, p. 96).
- Prove that when $n=3$ and the strict dominant energy condition holds, the noncompact component $\Sigma_\infty'$ of $\Sigma_\infty$ has $\int_{\Sigma_\infty'}K\,d\mathcal H^2>0$ (stated without proof in Eichmair, Huang, Lee and Schoen, 2016, §4, (11)–(12), pp. 96–97).
- Prove that when $n=3$ the curve $\partial(\Sigma_\infty'\cap C_r)$ has geodesic curvature $1/r+O(r^{-2})$ (stated without proof in Eichmair, Huang, Lee and Schoen, 2016, §4, p. 97).
- Prove that when $n=3$ the curve $\partial(\Sigma_\infty'\cap C_r)$ has length $2\pi r+O(1)$ (stated without proof in Eichmair, Huang, Lee and Schoen, 2016, §4, p. 97).
- Prove that when $n=3$, $\Sigma_\infty'\cap C_r$ is connected for large $r$ (Eichmair, Huang, Lee and Schoen, 2016, §4, p. 97).
- Prove that when $n>3$, $\Sigma_\infty$ is asymptotically flat and has zero energy for its induced metric $g_\infty$ (stated without proof in Eichmair, Huang, Lee and Schoen, 2016, Corollary 9, p. 96).
- Define, for a compact hypersurface $\Sigma$ in $M$ whose boundary lies on a coordinate cylinder, $F(\Sigma)=\int_{\partial\Sigma}\langle\partial_n,\eta\rangle\,d\mathcal H^{n-2}$, where $\eta$ is the outward unit normal of $\partial\Sigma$ in $\Sigma$ (Eichmair, Huang, Lee and Schoen, 2016, Definition 8, p. 98).
- Prove that when $n>3$, for every large $\rho$ there are $h_\rho\in(-\Lambda,\Lambda)$ and a $C^2$ vector field $X$ along the component of $\Sigma_{\rho,h_\rho}$ containing its boundary, equal to $\partial_n$ along that boundary, with $\langle X,\nu\rangle>0$, $D\theta^+(X)=0$ and $DF(X)\ge0$, the first variation of $F$ along $X$ (Eichmair, Huang, Lee and Schoen, 2016, Lemma 14, p. 100, and its proof, §5.4, pp. 105–107).
- Prove that when $n>3$ and $\Sigma_\infty$ is a limit, as in Lemma 8, of the components $\Sigma'_{\rho_j,h_{\rho_j}}$ for $\rho_j\to\infty$ and the heights $h_{\rho_j}$ of the previous step, $\int_{\Sigma_\infty}(|\nabla v|^2+Q_{\Sigma_\infty}v^2)\,d\mathcal H^{n-1}\ge0$ for every $v$ with $v-1\in W^{1,2}_{(3-n)/2}(\Sigma_\infty)$ (Eichmair, Huang, Lee and Schoen, 2016, §5.3, p. 101, and Lemma 17 and its proof, pp. 102–103).
- Prove that when $n>3$ and the strict dominant energy condition holds, $\int_{\Sigma_\infty'}(|\nabla v|^2+\frac{n-3}{4(n-2)}R_{\Sigma_\infty}v^2)\,d\mathcal H^{n-1}>0$ for every nonzero $v\in W^{1,2}_{(3-n)/2}(\Sigma_\infty')$, where $\Sigma_\infty'$ is the noncompact component of $\Sigma_\infty$ (Eichmair, Huang, Lee and Schoen, 2016, §5.3, (32), p. 104).
- Prove that when $n>3$ and the strict dominant energy condition holds, the conformal Laplacian $\Delta_{\Sigma_\infty}-\frac{n-3}{4(n-2)}R_{\Sigma_\infty}$ is an isomorphism from $W^{1,2}_{(3-n)/2}(\Sigma_\infty')$ onto $W^{-1,2}_{(-1-n)/2}(\Sigma_\infty')$ (stated without proof in Eichmair, Huang, Lee and Schoen, 2016, §5.3, p. 104).
- Prove that when $n>3$ every $C^{2,\alpha}_{\mathrm{loc}}$ solution $w$ of $\Delta_{\Sigma_\infty}w-\frac{n-3}{4(n-2)}R_{\Sigma_\infty}w=0$ on $\Sigma_\infty'$ with $w-1\in W^{1,2}_{(3-n)/2}(\Sigma_\infty')$ satisfies $w=1+O^{2,\alpha}(|x'|^{3-n})$ (used without proof in Eichmair, Huang, Lee and Schoen, 2016, §5.3, p. 104, citing Meyers, 1963, Theorem 2).
- Prove that when $n>3$ and the strict dominant energy condition holds, such a solution $w$ is positive on $\Sigma_\infty'$ (used without proof in Eichmair, Huang, Lee and Schoen, 2016, §5.3, p. 104).
- Prove that when $n>3$, the strict dominant energy condition holds and $\Sigma_\infty$ is the limit along the heights $h_{\rho_j}$ in the step on Lemma 17, there is $w$ on $\Sigma_\infty'$ with $w-1\in W^{1,2}_{(3-n)/2}(\Sigma_\infty')$ nonzero such that $w^{4/(n-3)}g_\infty$ is an asymptotically flat metric on $\Sigma_\infty'$ with zero scalar curvature and negative energy (Eichmair, Huang, Lee and Schoen, 2016, §5.3, p. 104).

A complete expansion should decompose the proof into:

1. Existence, asymptotic decay, and interior $C^{2,\alpha}$ curvature estimates for the capillary-regularized Jang equation $H(\Gamma_{f_t}) - \operatorname{tr}_{\Gamma_{f_t}}(k) = t f_t$ ($t > 0$) on asymptotically flat initial data sets.
2. Geometric blow-up analysis as $t \to 0^+$: showing that the blow-up boundary $\partial \Omega_{\pm}$ consists of smooth closed marginally outer/inner trapped hypersurfaces (MOTS/MITS) in dimensions $3 \le n \le 7$ (via Eichmair's regularity theory for $4 \le n \le 7$).
3. The Schoen–Yau identity for the scalar curvature of the Jang metric, $\bar R = 2(\mu - J(\omega)) + |h - k|^2 + 2|q|^2 - 2\operatorname{div}_{\bar g}(q)$, proving spectral nonnegativity of the conformal Laplacian on $(\tilde M, \bar g)$ and reducing $E \ge 0$ to the Riemannian positive mass theorem.
4. Direct MOTS construction and stability analysis (Eichmair–Huang–Lee–Schoen 2016) proving the full non-spin inequality $E \ge |P|$ for $3 \le n \le 7$.

## Sources

- R. Schoen and S.-T. Yau, [*Proof of the positive mass theorem. II*](https://doi.org/10.1007/BF01942062), Comm. Math. Phys. 79 (1981), 231–260, Theorem 1 and §§2–4.
- M. Eichmair, [*The Jang equation reduction of the spacetime positive energy theorem in dimensions less than eight*](https://doi.org/10.1007/s00220-013-1700-7), Comm. Math. Phys. 319 (2013), 575–593, Theorem 1.
- M. Eichmair, L.-H. Huang, D. A. Lee, and R. Schoen, [*The spacetime positive mass theorem in dimensions less than eight*](https://doi.org/10.4171/jems/584), J. Eur. Math. Soc. (JEMS) 18 (2016), 83–121, Theorem 1.
- D. A. Lee, [*Geometric Relativity*](https://doi.org/10.1090/gsm/201), Graduate Studies in Mathematics 201, AMS, 2019, Ch. 6, §§6.1–6.4, Theorem 6.1.
