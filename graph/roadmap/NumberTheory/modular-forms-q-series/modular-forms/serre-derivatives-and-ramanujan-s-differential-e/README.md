# Serre derivatives and Ramanujan's differential equations

Let $\Gamma$ be a subgroup of $\mathrm{SL}_2(\mathbb Z)$, viewed inside $\mathrm{GL}_2(\mathbb R)$, and let $f$ be a modular form of integral weight $k$ for $\Gamma$. Write $E_2$ for the weight-two Eisenstein series normalised to have constant Fourier coefficient one. The Serre derivative is the modular form of weight $k+2$ for the same group whose value at $z$ in the complex upper half-plane is

$$\partial_k f(z)=\frac{1}{2\pi i}\frac{df}{dz}(z)-\frac{k}{12}E_2(z)f(z).$$

## Idea

Differentiating the weight-$k$ transformation law also differentiates its factor $(cz+d)^k$, where $c,d$ are the bottom entries of the transforming matrix. The extra term is the obstruction to transforming with weight $k+2$. The nonmodular part of the transformation of $E_2$ cancels exactly that term; no change of group is needed.

## Statements

- [A weight-raising derivative at fixed level](a-weight-raising-derivative-at-fixed-level.md) — `Derivative.serreDerivativeMF`.

## In Mathlib

- [`Derivative.serreDerivative_slash_equivariant`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/Derivative.lean#L226 "Derivative.serreDerivative_slash_equivariant") — applying the weight-$k$ change of variable before the Serre derivative agrees with applying the weight-$(k+2)$ change of variable afterwards.
- [`Derivative.serreDerivative_E₄`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/RamanujanFormula.lean#L60 "Derivative.serreDerivative_E₄") — for the normalised Eisenstein series of weights four and six, the weight-four Serre derivative of $E_4$ equals $-E_6/3$.
