# The kernel of a map between quotient modules

Let $R$ and $S$ be rings with identity, not necessarily commutative, and let $\sigma:R\to S$ be a unital ring homomorphism. Let $M$ be a left $R$-module and $N$ a left $S$-module. Suppose $f:M\to N$ is $\sigma$-semilinear: it is additive and $f(rx)=\sigma(r)f(x)$ for $r\in R$ and $x\in M$.

Let $P\subseteq M$ and $Q\subseteq N$ be submodules with $f(P)\subseteq Q$. Write $\pi:M\to M/P$ for the quotient map. The induced map $\bar f:M/P\to N/Q$ sends $x+P$ to $f(x)+Q$. Its kernel is the following submodule of $M/P$:

$$
\ker\bar f=\pi\bigl(f^{-1}(Q)\bigr).
$$

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.ker_mapQ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean#L225 "Submodule.ker_mapQ"), with [Submodule.mapQ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean#L169 "Submodule.mapQ") and [Submodule.mapQ_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean#L173 "Submodule.mapQ_apply").
