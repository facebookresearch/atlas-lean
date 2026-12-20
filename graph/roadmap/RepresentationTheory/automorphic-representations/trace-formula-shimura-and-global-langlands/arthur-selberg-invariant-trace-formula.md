# Arthur–Selberg invariant trace formula

For any connected reductive group $G$ over a number field $K$, Arthur's invariant trace formula equates a geometric expansion in invariant weighted orbital integrals with a spectral expansion in invariant weighted characters over Levi subgroups.

Let $K$ be a number field and let $G$ be a connected reductive algebraic group over $K$ with minimal parabolic subgroup $P_0 = M_0 N_0$, Weyl group $W_0^G$, and norm-one adelic subgroup $G(\mathbb{A}_K)^1$. For a test function $f \in C_c^\infty(G(\mathbb{A}_K)^1)$, the integral $\int_{G(K) \backslash G(\mathbb{A}_K)^1} K_f(x, x)\,dx$ does not converge in general when $G$ is not anisotropic modulo center. Arthur introduces a truncation parameter $T \in \mathfrak{a}_0^+$ and a modified kernel $k^T(x, f)$ whose integral $J^T(f) = \int_{G(K) \backslash G(\mathbb{A}_K)^1} k^T(x, f)\,dx$ is a polynomial in $T$ for sufficiently regular $T$; its value $J(f) = J^{T_0}(f)$ at Arthur's canonical point $T_0$ is the **coarse non-invariant trace formula**, which Arthur refines into an **invariant** distribution $I(f)$ (invariant under conjugation by $G(\mathbb{A}_K)^1$).

**Theorem (Arthur–Selberg invariant trace formula).** For every $f \in \mathcal{H}(G(\mathbb{A}_K)^1)$ (smooth, compactly supported, and $K_\infty$-finite), there exists a conjugation-invariant distribution $I(f)$ satisfying both a fine geometric expansion and a fine spectral expansion:

$$\sum_{M \in \mathcal{L}} \frac{\lvert W_0^M \rvert}{\lvert W_0^G \rvert} \sum_{\gamma \in (M(K))_{M,S}} a^M(S, \gamma)\,I_M(\gamma, f) = I(f) = \sum_{t \ge 0} \sum_{M \in \mathcal{L}} \frac{\lvert W_0^M \rvert}{\lvert W_0^G \rvert} \int_{\Pi(M, t)} a^M(\pi)\,I_M(\pi, f)\,d\pi,$$

where:

- $\mathcal{L}$ is the finite set of Levi subgroups of $G$ containing $M_0$;
- on the **geometric side**, $S$ is a sufficiently large finite set of places (depending on the support of $f$), $a^M(S, \gamma)$ are global coefficients (reducing to volumes $\mathrm{vol}(M_\gamma(K) \backslash M_\gamma(\mathbb{A}_K)^1)$ for elliptic regular semisimple $\gamma$), and $I_M(\gamma, f)$ are Arthur's invariant weighted orbital integrals;
- on the **spectral side**, the sum over $t \ge 0$ decomposes by the norm of the imaginary part of the archimedean infinitesimal character, $a^M(\pi)$ are global spectral coefficients built from discrete-spectrum multiplicities and logarithmic derivatives of intertwining operators, and $I_M(\pi, f)$ are Arthur's invariant weighted characters (reducing for $M = G$ to the discrete-spectrum trace $\sum_{\pi} m_{\mathrm{disc}}(\pi) \mathrm{Tr} \pi(f)$).

## Expansion

Break into: (1) Arthur's truncation operator $\Lambda^T$ on $G(K) \backslash G(\mathbb{A}_K)^1$ and convergence of the truncated integral $J^T(f)$ using Borel–Harish-Chandra reduction theory; (2) polynomial dependence of $J^T(f)$ on $T$ and the coarse geometric/spectral expansions of $J(f)$; (3) fine geometric expansion into weighted orbital integrals $J_M(\gamma, f)$ and global coefficients $a^M(S, \gamma)$; (4) fine spectral expansion using Langlands's spectral decomposition via Eisenstein series and intertwining operators; and (5) Arthur's inductive construction of invariant distributions $I_M(\gamma, f)$ and $I_M(\pi, f)$ using the trace Paley–Wiener theorem and splitting formulas.

## Depends on

- [Selberg trace formula for compact quotients](selberg-trace-formula-compact-quotient.md), for the compact-quotient Selberg trace formula prototype
- [Orbital integrals, stable orbital integrals, and Shalika germ expansion](orbital-integrals-and-shalika-germs.md), for local orbital integrals entering the geometric side
- [Eisenstein series and their meromorphic continuation](../automorphic-forms-on-reductive-groups/eisenstein-series.md), for Eisenstein series and intertwining operators on the spectral side
- [Siegel sets and reduction theory for adelic groups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/reduction-theory-for-adelic-groups.md), for Siegel sets and reduction theory of $G(K) \backslash G(\mathbb{A}_K)^1$

## Proof depends on

- [Siegel sets and reduction theory for adelic groups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/reduction-theory-for-adelic-groups.md), for proving convergence of the truncated kernel integral via Siegel sets
- [Eisenstein series and their meromorphic continuation](../automorphic-forms-on-reductive-groups/eisenstein-series.md), for the spectral decomposition of $L^2(G(K) \backslash G(\mathbb{A}_K)^1)$ and Maass–Selberg relations
- [Orbital integrals, stable orbital integrals, and Shalika germ expansion](orbital-integrals-and-shalika-germs.md), for local weighted orbital integrals and $(G, M)$-families
- [Selberg trace formula for compact quotients](selberg-trace-formula-compact-quotient.md), for the anisotropic/elliptic core terms

## Sources

- J. Arthur, "The invariant trace formula. I. Local theory", J. Amer. Math. Soc. 1 (1988), 323–383 ([DOI](https://doi.org/10.1090/S0894-0347-1988-0928262-5)).
- J. Arthur, "The invariant trace formula. II. Global theory", J. Amer. Math. Soc. 1 (1988), 501–554, Theorem 0.1 ([DOI](https://doi.org/10.1090/S0894-0347-1988-0939691-8)).
- J. Arthur, "An introduction to the trace formula", Clay Math. Proc. 4, AMS, 2005, pp. 1–263, §23, Theorem 23.4 ([Clay](https://www.claymath.org/publications/harmonic-analysis-the-trace-formula-and-shimura-varieties/)).
