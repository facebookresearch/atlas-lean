# A weight-raising derivative at fixed level

Let $\Gamma$ be a subgroup of $\mathrm{SL}_2(\mathbb Z)$, viewed inside $\mathrm{GL}_2(\mathbb R)$, and let $f$ be a modular form of integral weight $k$ for $\Gamma$. Write $E_2$ for the weight-two Eisenstein series normalised to have constant Fourier coefficient one. The Serre derivative is the modular form of weight $k+2$ for the same group whose value at $z$ in the complex upper half-plane is

$$\partial_k f(z)=\frac{1}{2\pi i}\frac{df}{dz}(z)-\frac{k}{12}E_2(z)f(z).$$

Source: Mathlib, [`Derivative.serreDerivativeMF`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/Derivative.lean#L304 "Derivative.serreDerivativeMF").
