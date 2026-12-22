# Parametrizing a continuous character by its value at one

Let $p$ be prime. Let $R$ be a complete ultrametric normed ring and a $\mathbb Z_p$-algebra with bounded scalar multiplication. A continuous additive character is a continuous function $\kappa:\mathbb Z_p\to R$ with $\kappa(0)=1$ and $\kappa(x+y)=\kappa(x)\kappa(y)$. The map $\kappa\mapsto\kappa(1)-1$ is a bijection onto the elements $r\in R$ for which $r^n\to0$. Its inverse gives the unique continuous character satisfying $\kappa(1)=1+r$.

Source: Mathlib, [`PadicInt.continuousAddCharEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/AddChar.lean#L104 "PadicInt.continuousAddCharEquiv").
