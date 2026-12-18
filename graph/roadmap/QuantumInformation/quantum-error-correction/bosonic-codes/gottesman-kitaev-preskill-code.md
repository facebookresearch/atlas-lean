# Gottesman–Kitaev–Preskill code

Let $q$ and $p$ be the position and momentum operators of a harmonic oscillator, $[q, p] = i$, let $n \ge 2$ be an integer
and $\alpha > 0$. The ideal Gottesman–Kitaev–Preskill (GKP) code encoding a qudit of dimension $n$ in the oscillator is the
joint generalized $+1$ eigenspace, in the tempered distributions on $\mathbb{R}$, of the commuting displacement operators

$$S_q = e^{2\pi i q / \alpha}, \qquad S_p = e^{-i n p \alpha},$$

with logical operators $\bar Z = e^{2\pi i q / (n\alpha)}$ and $\bar X = e^{-i p \alpha}$. No nonzero vector of $L^2(\mathbb{R})$ is fixed
by $S_q$, since a function fixed by multiplication by $e^{2\pi i q/\alpha}$ is supported on the null set $\alpha\mathbb{Z}$.
The ideal code is spanned by the
non-normalizable Dirac combs $|\bar j\rangle = \sum_{s \in \mathbb{Z}} |q = \alpha(n s + j)\rangle$, $j = 0, \dots, n - 1$; for $n = 2$ and $\alpha = \sqrt{\pi}$ the code is symmetric in $q$ and $p$. By measuring
$S_q$ and $S_p$ (the values of $q$ modulo $\alpha$ and of $p$ modulo $2\pi/(n\alpha)$) and shifting back, the ideal code corrects
exactly every displacement $e^{-i u p} e^{i v q}$ with $|u| < \alpha/2$ and $|v| < \pi/(n\alpha)$. The normalizable
approximate codewords of finite squeezing (Sections IV–V there) replace the combs by Gaussian-damped sums of squeezed
states and correct such shifts only approximately.

## Expansion

Show that the position stabilizer equation on tempered distributions forces support on $\alpha\mathbb Z$ and permits only point masses, not their derivatives. Show that the momentum stabilizer equation forces the coefficient at $\alpha k$ to equal the coefficient at $\alpha(k+n)$ for every integer $k$. Prove the converse as well, identifying the joint fixed space with the span of the $n$ position Dirac combs.

## Depends on

- [Heisenberg commutation relations and Fourier intertwining](../../../Analysis/harmonic-analysis/time-frequency-representations/heisenberg-commutation-relations.md)
- [Weyl displacement operators and phase-space commutation relations](weyl-displacement-operators-and-phase-space-commutation.md)
- [Position Dirac combs for the GKP code](gkp-position-dirac-combs.md)

## Proof depends on

- [GKP stabilizer commutation and logical Pauli algebra](gkp-stabilizer-commutation-and-logical-paulis.md)
- [Exact modular decoding of small GKP oscillator shifts](gkp-oscillator-small-shift-decoding.md)

## Sources

- D. Gottesman, A. Kitaev and J. Preskill, *Encoding a qubit in an oscillator*, Phys. Rev. A 64 (2001), 012310, arXiv:quant-ph/0008040, Section II (shift-resistant qudit codes, "amplitude shifts by less than $r_1/2$ and phase shifts by less than $r_2/2$ can be corrected") and Section IV, equations (21)–(28).
