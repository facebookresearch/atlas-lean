# HHL inversion error after postselection on the well-conditioned flag

Let $A$ be a finite-dimensional Hermitian matrix of operator norm at most one, and let $\kappa\ge1$ be the HHL spectral cutoff. Suppose the unit input $|b\rangle=\sum_j\beta_j|u_j\rangle$ is supported on eigenstates $A|u_j\rangle=\lambda_j|u_j\rangle$ with $\lambda_j\ge 1/\kappa$. The normalized inverse on this subspace is the state

$$
|x\rangle=\frac{\sum_{j:\,\lambda_j\ge 1/\kappa}(\beta_j/\lambda_j)|u_j\rangle}
{\left\|\sum_{j:\,\lambda_j\ge 1/\kappa}(\beta_j/\lambda_j)|u_j\rangle\right\|_2}.
$$

Use the HHL inversion procedure with evolution-time parameter $t_0$, its sine-weighted phase-estimation clock, and filter cutoff $\kappa'=2\kappa$. For a clock label $k$ the eigenvalue estimate is $s=2\pi k/t_0$. The flag amplitudes for **well** and **ill** are respectively $f(s)$ and $g(s)$, with the remaining amplitude $\sqrt{1-f(s)^2-g(s)^2}$ on **nothing**. The filters of Eq. (A3) are

$$
(f(s),g(s))=
\begin{cases}
(1/(2\kappa s),0), & s\ge 1/\kappa,\\
(\sin\theta,\cos\theta)/2, & 1/(2\kappa)<s<1/\kappa,\\
(0,1/2), & s\le 1/(2\kappa),
\end{cases}
\qquad \theta=\frac{\pi}{2}\frac{s-1/(2\kappa)}{1/\kappa-1/(2\kappa)}.
$$

Uncompute the clock and postselect on **well**. In the error model in which everything except finite-precision phase estimation is exact, the normalized output $|\widetilde x\rangle$ satisfies

$$
\bigl\|\,|\widetilde x\rangle-|x\rangle\,\bigr\|_2=O(\kappa/t_0)
$$

for the clock resolution of the HHL algorithm. This is a vector-norm bound on the joint output: the ideal state on the right includes the same **well** flag and the uncomputed work registers in their initial states. It is conditional on the measurement outcome, not a lower bound on its probability.

## Depends on

- [Controlled powers of the simulated evolution](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation/controlled-powers.md)
- [Quantum Fourier transform matrix](../quantum-fourier-transform/qft-matrix.md)
- [Projective measurement and the Born rule](../povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

- [Tail bound for sine-weighted phase estimation](sine-weighted-phase-estimation-tail.md): the frequency-domain estimate used in the error analysis, on the offset interval of Eq. (A32).
- The normalized joint **well**/**ill** branch estimate of Theorem 1(2), Eq. (A5). On the stated input the ideal branch is entirely **well**; the proof of (A6) postselects first on the joint branch and then on **well**.

## Expansion

Separate the joint-branch estimate (A5) and its ingredients: the filter-variation estimate of Lemma 3, the conditional phase-error moments used at (A20), and the normalization and fidelity bounds (A12)–(A22).

## Sources

- A. W. Harrow, A. Hassidim and S. Lloyd, “Quantum algorithm for linear systems of equations”, *Physical Review Letters* **103** (2009), 150502; [arXiv:0811.3171v3](https://arxiv.org/abs/0811.3171v3), Appendix A (well-conditioned subspace and ancilla convention), A.1, Eqs. (A1)–(A3), and A.2, Theorem 1(3), Eq. (A6) and the paragraph proving it from the joint-flag estimate.
