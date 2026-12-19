# Reflection of the logarithmic derivative of zeta

Write $\zeta$ for the Riemann zeta function. Let $s\in\mathbb C\setminus\mathbb Z$ with $\zeta(s)\ne0$, write $L(u)=\zeta^{\prime}(u)/\zeta(u)$, and let $\psi$ be the logarithmic derivative of the gamma function. Then

$$L(s)=-L(1-s)+\log(2\pi)-\psi(s)+\frac{\pi}{2}\tan\!\left(\frac{\pi s}{2}\right).$$

## Idea

The logarithmic derivative converts the gamma and trigonometric factors in the zeta functional equation into additive terms. The negative sign in front of the reflected derivative comes from differentiating $1-s$.

## Statements

- [The correction terms under reflection about one half](the-correction-terms-under-reflection-about-one.md) — `logDeriv_riemannZeta_one_sub`.

## In Mathlib

- [`riemannZeta_one_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L178 "riemannZeta_one_sub") — The undifferentiated functional equation.
