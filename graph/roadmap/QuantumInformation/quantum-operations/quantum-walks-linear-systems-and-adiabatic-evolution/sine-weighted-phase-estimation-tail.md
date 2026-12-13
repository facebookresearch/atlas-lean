# Tail bound for sine-weighted phase estimation

Let $A$ be Hermitian, let $|u_j\rangle$ be a normalized eigenstate with eigenvalue $\lambda_j$, and fix a time $t_0>0$. Let $T\ge2$ be an integer. In the HHL phase-estimation procedure the clock has $T$ basis states and its amplitude at integer time $\tau$ is $\sqrt{2/T}\,\sin(\pi(\tau+1/2)/T)$ for $0\le\tau<T$. Apply the conditional evolution $e^{iA\tau t_0/T}$ to the eigenstate and read the clock in the Fourier basis. For an integer outcome $0\le k<T$, write $\delta=\lambda_jt_0-2\pi k$. Its amplitude is

$$
\alpha_{k\mid j}=\frac{\sqrt{2}}{T}\sum_{\tau=0}^{T-1}
 e^{i\tau\delta/T}\sin\!\left(\frac{\pi(\tau+1/2)}{T}\right).
$$

For offsets in the range $2\pi\le\delta\le T/10$, the amplitude and the probability of that outcome satisfy

$$
|\alpha_{k\mid j}|\le
\frac{4\pi\sqrt{2}}{(\delta^2-\pi^2)\bigl(1-(\delta^2+\pi^2)/(3T^2)\bigr)}
\le\frac{8\pi}{\delta^2},
\qquad |\alpha_{k\mid j}|^2\le\frac{64\pi^2}{\delta^4}.
$$

## Depends on

- [Controlled powers of a unitary](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation/controlled-powers.md)
- [Quantum Fourier transform matrix](../quantum-fourier-transform/qft-matrix.md)
- [Born weight of a basis outcome](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/finite-state/born-prob.md)

## Proof depends on

- [Closed form of a finite exponential sum](../../../ComputerScience/quantum-algorithms/phase-estimation-coefficient-bound/pe-amp-eq-div.md): Eqs. (A24)–(A26) sum the two exponentials in the sine window.
- [Cubic lower bound for sine](sine-cubic-lower-bound.md): $x-x^3/6\le\sin x$ for $x\ge0$.
- [Linear upper bound for sine](sine-linear-upper-bound.md): $\sin x\le x$ for $x\ge0$. Both sine bounds are used between Eqs. (A31) and (A32).

## Sources

- A. W. Harrow, A. Hassidim and S. Lloyd, “Quantum algorithm for linear systems of equations”, *Physical Review Letters* **103** (2009), 150502; [arXiv:0811.3171v3](https://arxiv.org/abs/0811.3171v3), Eq. (2), Appendix A.3, Eqs. (A23)–(A32), and Appendix A.2, which uses the squared-amplitude bound in the proof of (A4).
- Mathlib, [cubic lower bound for sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean#L165 "Real.sin_ge_sub_cube") and [linear upper bound for sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean#L56 "Real.sin_le").
