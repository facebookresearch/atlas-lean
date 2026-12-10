# Approximate Message Passing (AMP) and the Onsager reaction term

Approximate Message Passing (AMP) is a first-order iterative algorithm on dense random matrices that subtracts a history-dependent Onsager reaction term so that each iterate behaves asymptotically like a signal plus independent Gaussian noise.

Let $n \ge 1$ (and $m \ge 1$ in the asymmetric case) be dimensions.

**Definition (Donoho–Maleki–Montanari, 2009; Bayati–Montanari, 2011; Feng–Venkataramanan–Rush–Samworth, 2022).**

1. (Symmetric GOE AMP iteration.) Given a real symmetric random matrix $W \in \mathbb{R}^{n \times n}$ with $W \sim \mathrm{GOE}(n)$ (off-diagonal variance $1 / n$, diagonal variance $2 / n$), a sequence of Lipschitz (or weakly differentiable) coordinatewise denoiser functions $f_t : \mathbb{R} \to \mathbb{R}$ ($t \ge 0$, applied entrywise), and an initialization $x^0 \in \mathbb{R}^n$ independent of $W$ (with $f_{-1} \equiv 0$), the *symmetric AMP iteration* generates $(x^t)_{t \ge 0} \subset \mathbb{R}^n$ by

$$
x^{t + 1} = W f_t(x^t) - b_t\, f_{t - 1}(x^{t - 1}),
\qquad
b_t := \frac{1}{n} \sum_{i = 1}^{n} f_t'(x_i^t).
$$

The scalar memory term $-b_t f_{t - 1}(x^{t - 1})$ is the *Onsager reaction term*; it cancels the leading-order correlation between $W$ and the current iterate $f_t(x^t)$ that would otherwise corrupt naive power iteration.

2. (Asymmetric / compressed-sensing AMP iteration.) Given an i.i.d. Gaussian design matrix $A \in \mathbb{R}^{m \times n}$ with $A_{ij} \sim \mathcal{N}(0, 1 / m)$ ($m / n \to \delta \in (0, \infty)$), linear measurements $y = A x_0 + z \in \mathbb{R}^m$, and separable denoisers $\eta_t : \mathbb{R} \to \mathbb{R}$, the *Donoho–Maleki–Montanari AMP iteration* starts from $x^0 = 0$, $r^{-1} = 0$ and updates

$$
r^t = y - A x^t + \frac{1}{\delta}\, r^{t - 1} \cdot \frac{1}{n} \sum_{i = 1}^{n} \eta_{t - 1}'\bigl(x_i^{t - 1} + (A^\top r^{t - 1})_i\bigr),
\qquad
x^{t + 1} = \eta_t\bigl(x^t + A^\top r^t\bigr).
$$

In both settings, the Onsager divergence coefficient is the exact TAP (Thouless–Anderson–Palmer) reaction correction from mean-field spin-glass theory.

## Depends on

None.

## Proof depends on

None.

## Background

- [Sherrington–Kirkpatrick Hamiltonian](../sherrington-kirkpatrick-model/hamiltonian.md): Sherrington–Kirkpatrick model where the TAP Onsager reaction term originated

## Sources

- D. L. Donoho, A. Maleki, and A. Montanari, "Message-passing algorithms for compressed sensing", *Proceedings of the National Academy of Sciences* 106 (2009), 18914–18919, [doi:10.1073/pnas.0909892106](https://doi.org/10.1073/pnas.0909892106).
- M. Bayati and A. Montanari, "The Dynamics of Message Passing on Dense Graphs, with Applications to Compressed Sensing", *IEEE Transactions on Information Theory* 57 (2011), 764–785, §I, [doi:10.1109/TIT.2010.2094817](https://doi.org/10.1109/TIT.2010.2094817).
- O. Y. Feng, R. Venkataramanan, C. Rush, and R. J. Samworth, "A Unifying Tutorial on Approximate Message Passing", *Foundations and Trends in Machine Learning* 15 (2022), 335–536, §2, [doi:10.1561/2200000092](https://doi.org/10.1561/2200000092).
