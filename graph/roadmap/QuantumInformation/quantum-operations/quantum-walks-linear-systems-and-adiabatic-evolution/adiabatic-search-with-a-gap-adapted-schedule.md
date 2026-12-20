# Adiabatic search with a gap-adapted schedule succeeds in time of order the square root of N

Slowing the interpolation where the gap is small brings the rigorous adiabatic search error down to $C\sqrt{N}/\tau$ for total time $\tau$.

Let $n \ge 1$ and $N = 2^n$, let $|m\rangle \in \mathbb{C}^N$ be a marked basis state, let $|u\rangle = \frac{1}{\sqrt{N}}\sum_{x=0}^{N-1} |x\rangle$ be the uniform superposition, let $H_0 = I - |u\rangle\langle u|$ and $H_1 = I - |m\rangle\langle m|$, and let $g(s)$ be the gap between the two lowest eigenvalues of $(1 - s) H_0 + s H_1$, whose minimum is $g_{\min} = N^{-1/2}$.

For a schedule $f : [0, 1] \to [0, 1]$ and a total time $\tau > 0$, let $\psi_\tau$ solve $i\,\frac{d}{dt}\psi_\tau(t) = H_f(t/\tau)\,\psi_\tau(t)$ on $[0, \tau]$ with $\psi_\tau(0) = |u\rangle$, where $H_f(s) = (1 - f(s)) H_0 + f(s) H_1$, and call $\bigl\|(I - |m\rangle\langle m|)\,\psi_\tau(\tau)\bigr\|$ its adiabatic error.

(Jansen–Ruskai–Seiler 2007, Section VI, Example, claim (2)) There are a schedule $f : [0, 1] \to [0, 1]$, onto and strictly increasing, and a constant $C > 0$ such that for every $\tau > 0$ the adiabatic error is at most

$$
\frac{C}{\tau\, g_{\min}} = \frac{C \sqrt{N}}{\tau}.
$$

## Proof sketch

Take $f(0) = 0$ and $f'(s) = k\, g(f(s))^p$ with $k = \int_0^1 g(u)^{-p}\, du$ for some $1 < p < 2$. Then $k = O(g_{\min}^{1-p})$, and after the change of variables $u = f(s)$ both terms of the Jansen–Ruskai–Seiler bound are $O(k\, g_{\min}^{p-2}/\tau) = O(1/(\tau g_{\min}))$.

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

- S. Jansen, M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with applications to quantum computation*, J. Math. Phys. 48 (2007), 102111, Section VI, Example, claim (2) (arXiv:quant-ph/0603175v3). <https://doi.org/10.1063/1.2798382>
