# Matching real zeros with zeta zeros on the line

For a real $t$, put $s=1/2+it$, where $i^2=-1$. Let $\zeta$ be the Riemann zeta function and put $G(s)=\pi^{-s/2}\Gamma(s/2)$, where $\Gamma$ is the gamma function. Hardy’s real function is $Z(t)=\operatorname{Re}(G(s)\zeta(s))/|G(s)|$. Then $Z(t)=0$ if and only if $\zeta(1/2+it)=0$.

Source: Mathlib, [HardyZ, line 111](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/HardyZ.lean#L111 "hardyZ_eq_zero_iff").
