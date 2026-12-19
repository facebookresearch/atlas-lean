# Harmonic coordinate martingale and its bracket

Let $a^\omega(x)=a(\tau_x\omega)$ be a stationary ergodic symmetric conductivity on $\mathbb R^d$ with the moment bounds $\Lambda\in L^p$, $\lambda^{-1}\in L^q$, $1/p+1/q<2/d$, where $p,q\in[1,\infty]$. Assume also that $\Lambda(\tau_x\omega)$ and $\lambda(\tau_x\omega)^{-1}$ are locally essentially bounded in $x$ almost surely. Let $P_x^\omega$ be the law started at $x$ of the minimal diffusion $X$ for the form $\mathcal E_{a^\omega}$ on $L^2(\mathbb R^d,dx)$, with no factor $1/2$. Write $c_i^{\mathrm{rad}}$ for the radial primitive of the potential projection $U^i$ of the coordinate vector $e_i$. Use the continuous representative $y_i$ of the weakly harmonic class $x_i-c_i^{\mathrm{rad}}(x,\omega)$, anchored by $y_i(0,\omega)=0$. Set $y=(y_i)_{i=1}^d$ and $c(x,\omega)=x-y(x,\omega)$ everywhere.

For almost every $\omega$, $M_t=y(X_t,\omega)$ is a continuous square-integrable martingale under $P_0^\omega$ for the diffusion filtration. For $1\le i,j\le d$, put $H_i=e_i-U^i$ and $b_{ij}=H_i^\top a H_j$ on the environment space. Its quadratic covariation is

$$
\langle M^i,M^j\rangle_t=2\int_0^t b_{ij}(\tau_{X_s}\omega)\,ds\qquad(t\ge0).
$$

## Depends on

- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Local energy space of a conductivity](local-conductivity-energy.md)
- [The corrector as a radial primitive](radial-primitive-of-the-corrector.md)
- [Potential projection in the conductivity inner product](potential-projection-for-conductivities.md)
- [Martingales indexed by a preordered set](../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Quadratic variation of continuous local martingales](../../../../Probability/martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)

## Proof depends on

- [De Giorgi–Nash–Moser interior Hölder regularity](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/de-giorgi-nash-moser-holder-regularity.md)
- [Weak harmonicity of corrected coordinates](weak-harmonic-coordinates.md)
- [Conservativeness of the conductivity diffusion](conservativeness-of-the-conductivity-diffusion.md)
- [Ergodicity of the medium along the conductivity diffusion](ergodicity-for-the-conductivity-diffusion.md)

## Expansion

Pass from local energy to $H^1$ on balls using local ellipticity. Identify the continuous harmonic representatives there and check agreement on overlaps. Use shrinking ball averages of the radial primitive to verify the anchor at zero, not just a separately assigned value. Check the starting-point condition of Theorem 4.1 for this version, compute the scalar energy density, then use stationarity and polarization.

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §4.3, Theorems 4.1–4.2 and the calculation of the energy density, pp. 1557–1558; §5, p. 1560.
