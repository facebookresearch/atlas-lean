# Diagonal replacement lemma for the iterated operator $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$

At each step of the continued-fraction resolvent recursion for 2D AKPZ and 2D SBE, the off-diagonal Fourier contractions of $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$ are dominated by the diagonal operator, reducing the infinite-dimensional recursion to a 1D integral operator in the logarithmic scale variable.

For a positive nonincreasing function $G : (0, 1] \to [1, \infty)$ obeying slowly varying logarithmic growth in $r^{-1}$ and regularity bounds (as produced inductively in the resolvent recursion), consider the nonnegative self-adjoint operator on $\mathcal{H}_n$ ($n \ge 2$):

$$
\mathcal{T}_G := \mathcal{A}_+^* \Bigl(\mu - \mathcal{L}_0\, G(\mu - \mathcal{L}_0)\Bigr)^{-1} \mathcal{A}_+ = \mathcal{T}_G^{\mathrm{diag}} + \mathcal{T}_G^{\mathrm{off}},
$$

where $\mathcal{T}_G^{\mathrm{diag}}$ is the diagonal Fourier multiplier obtained by contracting the two newly created momenta $(k_1, k_2)$ with the same momentum pair in $\mathcal{A}_+^*$, and $\mathcal{T}_G^{\mathrm{off}}$ gathers the cross-pairing off-diagonal terms.

**Lemma (Replacement lemma, CET 2023 and Haunschmid-Sibitz–De Gaspari 2024).** Under the admissibility hypotheses on $G$ and on the chaos degree $n \ll \log\log(1 + \mu^{-1})$, for every $\psi \in \mathcal{H}_n$:

1. *(Diagonal asymptotic evaluation.)* The Fourier multiplier of $\mathcal{T}_G^{\mathrm{diag}}$ is controlled above and below by $(-\mathcal{L}_0)\, \widetilde{G}(\mu - \mathcal{L}_0)$ (for AKPZ) and by the nonnegative anisotropic directional multiplier $-(\mathfrak{w}\cdot\nabla)^2\, \widetilde{G}(\mu - \mathcal{L}_0)$ (for 2D SBE), where $\widetilde{G}(x) \asymp \int_x^1 \frac{dr}{r\, G(r)}$ (for AKPZ) and $\widetilde{G}(x) \asymp \int_x^1 \frac{dr}{r\, G(r)^{1/2}}$ (for 2D SBE, after integrating the angular factor against $\frac{(\mathfrak{w}\cdot k)^2}{|k|^2}$).
2. *(Off-diagonal control.)* The off-diagonal quadratic form $|\langle \psi, \mathcal{T}_G^{\mathrm{off}} \psi \rangle|$ is bounded by an explicit small multiple of $\langle \psi, (-\mathcal{L}_0) \widetilde{G}(\mu - \mathcal{L}_0) \psi \rangle$ (with explicit quantitative dependence on $n$), allowing $\mathcal{T}_G$ to be bracketed in quadratic-form sense by scalar multiples of its diagonal part at every induction step.

## Depends on

- [Finite-chaos truncated generator and alternating continued-fraction resolvent bounds](truncated-generator-resolvent-and-recursive-bounds.md)

## Proof depends on

- [Finite-chaos truncated generator and alternating continued-fraction resolvent bounds](truncated-generator-resolvent-and-recursive-bounds.md)

## Expansion

Decompose the diagonal replacement lemma into four concrete analytical estimates:
1. **Explicit split $\mathcal{T}_G = \mathcal{T}_G^{\mathrm{diag}} + \mathcal{T}_G^{\mathrm{off}}$ on $\mathcal{H}_n$:** expand $\langle \psi, \mathcal{A}_+^* (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+ \psi \rangle$ into the $n$ diagonal pairings and $n(n-1)$ cross-pairings (CET CPAM 2023, Section 4; Haunschmid-Sibitz 2024, Chapter 3, Appendix 3.A).
2. **Diagonal loop integral asymptotics:** evaluate the 2D momentum loop integral over $|k_1|, |k_2| \le 1$ with fixed sum $k_1 + k_2 = k$, proving the isotropic $\int \frac{dr}{r G(r)}$ scaling for 2D AKPZ (where $\langle k_1, Q k_2 \rangle^2$ averages isotropically) and the anisotropic $\int \frac{dr}{r G(r)^{1/2}}$ scaling for 2D SBE (where $(\mathfrak{w}\cdot k)^2$ creates a directional anisotropy in the denominator).
3. **Off-diagonal Cauchy–Schwarz and Schur test:** bound the cross-pairing kernel using the Cauchy–Schwarz inequality with tuned momentum weights and show the resulting factor is bounded by $C n^2 / \text{(logarithmic denominator)}$ (CET CPAM 2023, Lemma 4.3; Haunschmid-Sibitz 2024, Proposition 3.4.2).
4. **Inductive propagation of $G$-admissibility:** verify that the updated multiplier $\widetilde{G}$ preserves the exact monotonicity and logarithmic-derivative bounds needed for the next chaos step.

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Section 4, Lemma 4.3, [Wiley](https://doi.org/10.1002/cpa.22108).
- L. A. Haunschmid-Sibitz, *Scaling Limits and Critical Phenomena in Interacting Particle Systems*, PhD thesis, TU Wien (2024), Chapter 3 (joint with D. De Gaspari), pp. 85–118, Appendix 3.A, [TU Wien](https://repositum.tuwien.at/handle/20.500.12708/201133).
