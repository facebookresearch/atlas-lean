# Self-dual Haar measure on a local field

Let $F$ be $\mathbb{R}$, $\mathbb{C}$ or a finite extension of $\mathbb{Q}_p$, with its standard additive character $\psi$:

- on $\mathbb{R}$, $\psi(x) = e^{-2\pi i x}$;
- on $\mathbb{Q}_p$, the character with $\psi|_{\mathbb{Z}_p} = 1$ and $\psi(1/p^n) = e^{2\pi i/p^n}$ for all $n \ge 1$;
- on a finite separable extension $F$ of $F_0 = \mathbb{R}$ or $F_0 = \mathbb{Q}_p$, the composite $\psi_0 \circ \operatorname{Tr}_{F/F_0}$ with the
  character $\psi_0$ of $F_0$.

A Schwartz–Bruhat function on $F$ is a Schwartz function if $F$ is $\mathbb{R}$ or $\mathbb{C}$ (viewed as $\mathbb{R}^2$), and a
locally constant function of compact support if $F$ is nonarchimedean. For a Haar measure $dx$ on $F$ and a
Schwartz–Bruhat function $f$, the Fourier transform is $\hat f(y) = \int_F f(x)\,\psi(xy)\,dx$. The **self-dual** Haar
measure on $F$, relative to $\psi$, is the unique Haar measure for which the Fourier inversion formula
$f(x) = \int_F \hat f(y)\,\psi(-xy)\,dy$ holds for every Schwartz–Bruhat function $f$ and every $x \in F$.

## Depends on

- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for Haar measures on $F$

## Sources

- B. Poonen, *Tate's thesis*, lecture notes for MIT 18.786 (Spring 2015), PDF of 2025-10-11,
  <https://math.mit.edu/~poonen/786/notes.pdf>: §4.3, the standard additive characters after Definition 4.5, p. 15;
  §4.4, Definition 4.6 (Schwartz–Bruhat functions), p. 15; §4.5, Definition 4.7 and the paragraph after it, p. 16 (the
  Fourier transform, and the scaling of $dx$ for which Fourier inversion holds).
