# Composition of quotient maps for nested submodules

Let $M$ be a left module over a ring $R$ with identity, not necessarily
commutative. For submodules $U\subseteq V$ of $M$, let
$\pi_{U,V}:M/U\to M/V$ be the $R$-linear map sending $x+U$ to $x+V$ for
$x\in M$. For any three submodules $U\subseteq V\subseteq W$ of $M$,

$$
\pi_{V,W}\circ\pi_{U,V}=\pi_{U,W}.
$$

## Sources

- The mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Mathlib.LinearAlgebra.Quotient.Basic`, `Submodule.factor_comp` for the
  composition law and `Submodule.factor` and `Submodule.factor_mk` for the maps.
