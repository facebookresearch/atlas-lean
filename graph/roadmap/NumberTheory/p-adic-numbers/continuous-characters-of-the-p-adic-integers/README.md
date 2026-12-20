# Continuous characters of the p-adic integers

Let $p$ be prime. Let $R$ be a complete ultrametric normed ring and a $\mathbb Z_p$-algebra with bounded scalar multiplication. A continuous additive character is a continuous function $\kappa:\mathbb Z_p\to R$ with $\kappa(0)=1$ and $\kappa(x+y)=\kappa(x)\kappa(y)$. The map $\kappa\mapsto\kappa(1)-1$ is a bijection onto the elements $r\in R$ for which $r^n\to0$. Its inverse gives the unique continuous character satisfying $\kappa(1)=1+r$.

## Idea

On the natural numbers the character law forces $\kappa(n)=(1+r)^n$. Since the natural numbers are dense in $\mathbb Z_p$, these values determine a continuous character if one exists. Its extension is the binomial series $\sum_{j\geq0}\binom{x}{j}r^j$: the coefficients $r^j$ tend to zero and the binomial polynomials are bounded on $\mathbb Z_p$.

## Statements

- [Parametrizing a continuous character by its value at one](parametrizing-a-continuous-character-by-its-valu.md) — `PadicInt.continuousAddCharEquiv`.

## In Mathlib

- [`PadicInt.coe_addChar_of_value_at_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/AddChar.lean#L86 "PadicInt.coe_addChar_of_value_at_one") — the inverse map is the Mahler series with coefficients $r^j$.
