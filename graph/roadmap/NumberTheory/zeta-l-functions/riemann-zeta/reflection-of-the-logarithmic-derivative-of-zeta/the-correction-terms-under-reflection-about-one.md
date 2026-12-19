# The correction terms under reflection about one half

Write $\zeta$ for the Riemann zeta function. Let $s\in\mathbb C\setminus\mathbb Z$ with $\zeta(s)\ne0$, write $L(u)=\zeta^{\prime}(u)/\zeta(u)$, and let $\psi$ be the logarithmic derivative of the gamma function. Then

$$L(s)=-L(1-s)+\log(2\pi)-\psi(s)+\frac{\pi}{2}\tan\!\left(\frac{\pi s}{2}\right).$$

Source: Mathlib, [RiemannZetaLogDeriv, line 35](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/RiemannZetaLogDeriv.lean#L35 "logDeriv_riemannZeta_one_sub").
