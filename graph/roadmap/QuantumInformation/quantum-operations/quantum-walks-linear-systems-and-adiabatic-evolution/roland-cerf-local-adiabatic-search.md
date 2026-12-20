# Roland–Cerf local adiabatic search time

Applying the adiabatic condition locally, with the interpolation rate proportional to the squared gap, gives adiabatic search running time $\frac{\pi}{2\varepsilon}\sqrt{N}$ for large $N$.

Let $n \ge 1$ and $N = 2^n$, let $|m\rangle \in \mathbb{C}^N$ be a marked basis state, let $|u\rangle = \frac{1}{\sqrt{N}}\sum_{x=0}^{N-1} |x\rangle$ be the uniform superposition, let $H_0 = I - |u\rangle\langle u|$ and $H_1 = I - |m\rangle\langle m|$, and let $g(s)$ be the gap between the two lowest eigenvalues of $(1 - s) H_0 + s H_1$, whose minimum is $g_{\min} = N^{-1/2}$.

(Roland–Cerf 2002, Section "Global vs local adiabatic evolution") Let $0 < \varepsilon \ll 1$. The schedule $s(t)$ with $s(0) = 0$ and

$$
\frac{ds}{dt} = \varepsilon\, g(s)^2 = \varepsilon\Bigl[1 - 4\,\frac{N - 1}{N}\, s(1 - s)\Bigr]
$$

satisfies

$$
t(s) = \frac{1}{2\varepsilon}\,\frac{N}{\sqrt{N - 1}}\Bigl[\arctan\bigl(\sqrt{N - 1}\,(2s - 1)\bigr) + \arctan\sqrt{N - 1}\Bigr],
$$

and for $N \gg 1$ it reaches $s = 1$ at time $T = \frac{\pi}{2\varepsilon}\sqrt{N}$, compared with $T \ge N/\varepsilon$ when the same adiabatic condition is imposed on the linear schedule.

## Proof sketch

Separate variables and integrate $dt = ds / (\varepsilon\, g(s)^2)$; at $s = 1$ the bracket tends to $\pi$ as $N \to \infty$.

## Depends on

- [Spectral gap of the adiabatic Grover Hamiltonian](adiabatic-unstructured-search-and-local-schedule-speedup.md)
- [Linear interpolation of Hamiltonians](../../not-yet-classified/part-01/adiabatic-evolution/linear-interpolation.md)
- [Instantaneous spectral gap](../../not-yet-classified/part-01/adiabatic-evolution/spectral-gap.md)
- [Minimum spectral gap](../../not-yet-classified/part-01/adiabatic-evolution/min-spectral-gap.md)

## Proof depends on

- [Spectral gap of the adiabatic Grover Hamiltonian](adiabatic-unstructured-search-and-local-schedule-speedup.md)

## Sources

- J. Roland and N. J. Cerf, *Quantum search by local adiabatic evolution*, Phys. Rev. A 65 (2002), 042308, Section "Global vs local adiabatic evolution". <https://doi.org/10.1103/PhysRevA.65.042308>
