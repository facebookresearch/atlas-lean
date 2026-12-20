# Ramanujan’s derivative identity for the weight-two series

For $z$ in the complex upper half-plane, let $E_2$ and $E_4$ be the Eisenstein series of weights two and four, respectively, normalised to have constant Fourier coefficient one. Write $D=(2\pi i)^{-1}d/dz$ for the normalised derivative. Then

$$D E_2(z)=\frac{E_2(z)^2-E_4(z)}{12}.$$

## Idea

In the nome $q=e^{2\pi i z}$, the operator becomes $q\,d/dq$. It kills constants, consistent with the cancellation of the constant terms of $E_2^2$ and $E_4$.

## Statements

- [Differentiating the normalised Eisenstein series of weight two](differentiating-the-normalised-eisenstein-series.md) — `Derivative.normalizedDerivOfComplex_E₂`.

## In Mathlib

- [`EisensteinSeries.E2`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/EisensteinSeries/E2/Defs.lean#L60 "EisensteinSeries.E2") — normalisation of the weight-two series.
