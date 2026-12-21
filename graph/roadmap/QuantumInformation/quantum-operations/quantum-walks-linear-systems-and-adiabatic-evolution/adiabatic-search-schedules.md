# Adiabatic search with the linear schedule succeeds in time of order N

With the linear interpolation, the rigorous adiabatic theorem bounds the adiabatic search error by $C N/\tau$ for total time $\tau$, so time of order $N$ suffices.

Let $n \ge 1$ and $N = 2^n$, let $|m\rangle \in \mathbb{C}^N$ be a marked basis state, let $|u\rangle = \frac{1}{\sqrt{N}}\sum_{x=0}^{N-1} |x\rangle$ be the uniform superposition, let $H_0 = I - |u\rangle\langle u|$ and $H_1 = I - |m\rangle\langle m|$, and let $g(s)$ be the gap between the two lowest eigenvalues of $(1 - s) H_0 + s H_1$, whose minimum is $g_{\min} = N^{-1/2}$.

For a schedule $f : [0, 1] \to [0, 1]$ and a total time $\tau > 0$, let $\psi_\tau$ solve $i\,\frac{d}{dt}\psi_\tau(t) = H_f(t/\tau)\,\psi_\tau(t)$ on $[0, \tau]$ with $\psi_\tau(0) = |u\rangle$, where $H_f(s) = (1 - f(s)) H_0 + f(s) H_1$, and call $\bigl\|(I - |m\rangle\langle m|)\,\psi_\tau(\tau)\bigr\|$ its adiabatic error.

(Jansen–Ruskai–Seiler 2007, Section VI, Example, claim (1)) For the linear schedule $f(s) = s$ there is a constant $C > 0$ such that for every $\tau > 0$ the adiabatic error is at most

$$
\frac{C}{\tau\, g_{\min}^2} = \frac{C N}{\tau}.
$$

## Proof sketch

The gap satisfies $\int_0^1 g(s)^{-p}\, ds = O(g_{\min}^{1-p})$ for $p > 1$ and $\|H_1 - H_0\| \le 2$; insert these into the Jansen–Ruskai–Seiler bound in terms of $\int \|\dot H\|^2 / g^3$ and $\int \|\ddot H\| / g^2$.

## Depends on

- [Spectral gap of the adiabatic Grover Hamiltonian](adiabatic-unstructured-search-and-local-schedule-speedup.md)
- [Linear interpolation of Hamiltonians](../../not-yet-classified/part-01/adiabatic-evolution/linear-interpolation.md)
- [Instantaneous spectral gap](../../not-yet-classified/part-01/adiabatic-evolution/spectral-gap.md)
- [Minimum spectral gap](../../not-yet-classified/part-01/adiabatic-evolution/min-spectral-gap.md)
- [Rescaled Schrödinger adiabatic evolution](../../not-yet-classified/part-01/adiabatic-evolution/is-adiabatic-evolution.md)
- [Adiabatic error](../../not-yet-classified/part-01/adiabatic-evolution/adiabatic-error.md)

## Proof depends on

- [Rigorous quantum adiabatic theorem and inverse-gap-squared scaling](rigorous-quantum-adiabatic-theorem-and-gap-scaling.md)
- [Spectral gap of the adiabatic Grover Hamiltonian](adiabatic-unstructured-search-and-local-schedule-speedup.md)

## Sources

- S. Jansen, M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with applications to quantum computation*, J. Math. Phys. 48 (2007), 102111, Section VI, Example, claim (1) (arXiv:quant-ph/0603175v3). <https://doi.org/10.1063/1.2798382>
