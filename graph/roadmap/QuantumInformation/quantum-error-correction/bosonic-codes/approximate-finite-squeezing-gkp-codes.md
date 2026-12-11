# Finite-squeezing approximate GKP codes and asymptotic shift-error scaling

Replacing each position eigenstate in the ideal GKP qubit codewords by a normalized Gaussian of width $\Delta$, and weighting the peaks by a Gaussian envelope of width $\kappa^{-1}$, gives normalizable approximate codewords; in the symmetric case $\alpha = \sqrt{\pi}$, $\kappa = \Delta$, Gottesman, Kitaev and Preskill bound the failure probability of modular quadrature recovery by a sum of Gaussian tails that is asymptotic to $\frac{2\Delta}{\pi} e^{-\pi/(4\Delta^2)}$ as $\Delta \to 0$, and find mean photon number $\langle \hat{a}^\dagger \hat{a} \rangle + \frac{1}{2} \approx \Delta^{-2}$.

Let $\alpha > 0$, let $\hat{q}, \hat{p}$ be the position and momentum operators on $L^2(\mathbb{R})$ with position eigenstates $|q\rangle$, let $\hat{a}$ be the annihilation operator, and let $T(a)$ denote the translation of $q$ by $a$. The ideal qubit ($n = 2$) GKP codewords $|0_{\mathrm{GKP}}\rangle, |1_{\mathrm{GKP}}\rangle$ are formal superpositions of position eigenstates supported on $\alpha(2\mathbb{Z})$ and $\alpha(2\mathbb{Z} + 1)$ respectively; the square lattice is $\alpha = \sqrt{\pi}$.

(Gottesman–Kitaev–Preskill 2001, Section IV, equations (26)–(27) and Fig. 1; Section V, equations (30)–(39))

**(1) Finitely squeezed approximate codewords.** Replace the position eigenstate at the origin by the normalized Gaussian of width $\Delta > 0$,

$$
|\psi_0\rangle = \int_{-\infty}^{\infty} \frac{dq}{(\pi\Delta^2)^{1/4}}\, e^{-q^2/(2\Delta^2)}\, |q\rangle,
$$

and, for $\kappa > 0$, define the approximate codewords

$$
|\tilde{0}\rangle = N_0 \sum_{s=-\infty}^{\infty} e^{-\frac{1}{2}\kappa^2 (2s\alpha)^2}\, T(2s\alpha)|\psi_0\rangle, \qquad |\tilde{1}\rangle = N_1 \sum_{s=-\infty}^{\infty} e^{-\frac{1}{2}\kappa^2 ((2s+1)\alpha)^2}\, T((2s+1)\alpha)|\psi_0\rangle,
$$

with normalization factors $N_0, N_1$: sums of Gaussians of width $\Delta$ centred at the sites of the ideal codeword, weighted by a Gaussian envelope of width $\kappa^{-1}$. When $\kappa\alpha$ and $\Delta/\alpha$ are small compared to one, $N_0 \approx N_1 \approx (4\kappa^2\alpha^2/\pi)^{1/4}$, and the two approximate codewords have a small overlap if $\Delta$ is small compared to $\alpha$ and $\kappa$ is small compared to $\pi/\alpha$.

**(2) Error bound and mean photon number in the symmetric case.** Take $\alpha = \sqrt{\pi}$ and $\kappa = \Delta$. Recovery measures $q$ and $p$ modulo $\sqrt{\pi}$ and corrects the observed shift; in the state $|\tilde{0}\rangle$ it fails when $q$ is closer to an odd multiple of $\sqrt{\pi}$ than to an even one, and in $(|\tilde{0}\rangle + |\tilde{1}\rangle)/\sqrt{2}$ when $p$ is. Summing the contributions from the tails of all the Gaussians in the approximate position and momentum densities, Gottesman, Kitaev and Preskill bound the error probability $p_{\mathrm{err}}(\Delta)$ by

$$
p_{\mathrm{err}}(\Delta) < \frac{2}{\sqrt{\pi}}\Bigl(\sum_{m=-\infty}^{\infty} e^{-4\pi\Delta^2 m^2}\Bigr) \cdot 2\int_{\sqrt{\pi}/2}^{\infty} e^{-q^2/\Delta^2}\, dq \;\sim\; \frac{2\Delta}{\pi}\, e^{-\pi/(4\Delta^2)} \qquad (\Delta \to 0),
$$

the asymptotic relation being that of the upper bound, not of $p_{\mathrm{err}}$ itself. The mean photon number of these approximate codewords satisfies

$$
\langle \hat{a}^\dagger \hat{a} \rangle + \frac{1}{2} = \frac{1}{2}\langle \hat{p}^2 + \hat{q}^2 \rangle \approx \Delta^{-2}
$$

for small $\Delta$.

## Depends on

- [Gottesman–Kitaev–Preskill code](gottesman-kitaev-preskill-code.md)
- [GKP stabilizer commutation and logical Pauli algebra](gkp-stabilizer-commutation-and-logical-paulis.md)
- [Weyl displacement operators and phase-space commutation relations](weyl-displacement-operators-and-phase-space-commutation.md)

## Proof depends on

- [GKP stabilizer commutation and logical Pauli algebra](gkp-stabilizer-commutation-and-logical-paulis.md)

## Sources

- D. Gottesman, A. Kitaev and J. Preskill, *Encoding a qubit in an oscillator*, Phys. Rev. A 64 (2001), 012310, Section IV, equations (26)–(27) and Fig. 1, and Section V, equations (30)–(39), as read in arXiv:quant-ph/0008040v3 (ar5iv HTML rendering). <https://doi.org/10.1103/PhysRevA.64.012310>
